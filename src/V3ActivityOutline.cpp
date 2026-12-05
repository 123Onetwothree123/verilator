// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Outline clocked NBA computation into activity regions
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
//
//  V3ActivityOutline moves pure NBA right-hand sides out of clocked always
//  blocks into separate clocked always blocks marked with activityNext().
//  Each new block computes one 'activity region', so V3Sched/V3Order emit it
//  as its own CFunc and V3Activity can gate the whole region with one activity
//  bit. The original always block keeps the non-blocking commits (and all
//  impure statements), which are cheap.
//
//  The candidate graph is built on the NBA assignments of one clocked block:
//  a node is a candidate, an edge means one candidate reads a variable written
//  by another. The GSIM-style hard contractions (out-degree 1, in-degree 1,
//  same predecessor set, same target) form atomic components; a dynamic
//  program then partitions the components into regions, minimizing the number
//  of graph edges crossing region boundaries within a size limit.
//
//  This pass is experimental, off by default, and only handles simple clocked
//  blocks. Anything it cannot prove safe is left untouched.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3ActivityOutline.h"

#include "V3SharedTmps.h"
#include "V3Stats.h"

#include <algorithm>
#include <array>
#include <limits>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VscpSet = std::unordered_set<AstVarScope*>;

// Outlined regions compare inputs with shadows, so 4-state integral values
// are usable too. Aggregates and dynamic types are not.
bool isComparableVar(const AstVarScope* vscp) {
    const AstBasicDType* const dtypep = VN_CAST(vscp->dtypep()->skipRefp(), BasicDType);
    return dtypep && dtypep->isIntegralOrPacked() && dtypep->width() > 0
           && dtypep->width() <= 4096;
}

bool isExternallyWritable(const AstVarScope* vscp) {
    const AstVar* const varp = vscp->varp();
    return varp->isSigPublic() || varp->isSigModPublic() || varp->isSigUserRWPublic()
           || varp->isInout() || varp->isWrittenByDpi();
}

//######################################################################
// Count all non-initial writes to each variable. Initial values are one-shot
// and do not conflict with a clocked writer.
class WriteCountVisitor final : public VNVisitorConst {
    std::unordered_map<const AstVarScope*, uint32_t>& m_counts;
    bool m_inOnce = false;

    void visit(AstInitial* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStatic* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstFinal* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeVarRef* nodep) override {
        if (m_inOnce) return;
        if (nodep->access().isWriteOrRW()) ++m_counts[nodep->varScopep()];
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    WriteCountVisitor(AstNetlist* nodep, std::unordered_map<const AstVarScope*, uint32_t>& counts)
        : m_counts{counts} {
        iterateConst(nodep);
    }
};

//######################################################################
// Collect the variables written by a left-hand side subtree
class LhsWriteVisitor final : public VNVisitorConst {
    VscpSet& m_writes;

    void visit(AstNodeVarRef* nodep) override {
        if (nodep->access().isWriteOrRW()) m_writes.emplace(nodep->varScopep());
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    LhsWriteVisitor(AstNode* nodep, VscpSet& writes)
        : m_writes{writes} {
        iterateConst(nodep);
    }
};

//######################################################################
// Collect the variables read by a sensitivity list
class TriggerVisitor final : public VNVisitorConst {
    VscpSet& m_triggers;

    void visit(AstNodeVarRef* nodep) override {
        if (nodep->access().isReadOrRW()) m_triggers.emplace(nodep->varScopep());
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    TriggerVisitor(AstNode* nodep, VscpSet& triggers)
        : m_triggers{triggers} {
        iterateConst(nodep);
    }
};

//######################################################################
// Test whether an expression can be evaluated unconditionally in a separate
// clocked block. On success, collect its read set.
enum class RhsFail : uint8_t { NONE, ACCESS, LOCAL, TRIGGER, BLOCKING, TYPE, EXTERNAL, IMPURE };

class RhsVisitor final : public VNVisitorConst {
    bool m_ok = true;
    RhsFail m_fail = RhsFail::NONE;
    VscpSet& m_reads;
    const VscpSet& m_triggers;
    const VscpSet& m_blockingWrites;

    void fail(RhsFail reason) {
        if (m_ok) {
            m_ok = false;
            m_fail = reason;
        }
    }
    void visit(AstNodeVarRef* nodep) override {
        if (!m_ok) return;
        if (!nodep->access().isReadOnly()) {
            fail(RhsFail::ACCESS);
            return;
        }
        AstVarScope* const vscp = nodep->varScopep();
        if (!vscp || vscp->varp()->isFuncLocal()) {
            fail(RhsFail::LOCAL);
            return;
        }
        if (m_triggers.count(vscp)) {
            fail(RhsFail::TRIGGER);
            return;
        }
        if (m_blockingWrites.count(vscp)) {
            fail(RhsFail::BLOCKING);
            return;
        }
        if (isExternallyWritable(vscp)) {
            fail(RhsFail::EXTERNAL);
            return;
        }
        if (!isComparableVar(vscp)) {
            fail(RhsFail::TYPE);
            return;
        }
        m_reads.emplace(vscp);
    }
    void visit(AstNodeCCall* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstCMethodHard* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstCStmt* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstFuncRef* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstRand* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstRandRNG* nodep) override { fail(RhsFail::IMPURE); }
    void visit(AstNode* nodep) override {
        if (!m_ok) return;
        if (!nodep->isPure()) {
            fail(RhsFail::IMPURE);
            return;
        }
        iterateChildrenConst(nodep);
    }

public:
    RhsVisitor(AstNode* nodep, VscpSet& reads, const VscpSet& triggers,
               const VscpSet& blockingWrites)
        : m_reads{reads}
        , m_triggers{triggers}
        , m_blockingWrites{blockingWrites} {
        iterateConst(nodep);
    }
    bool ok() const { return m_ok; }
    RhsFail failReason() const { return m_fail; }
};

//######################################################################
// Test that a statement expression has no design side effects
class NoWritePureVisitor final : public VNVisitorConst {
    bool m_ok = true;

    void visit(AstNodeVarRef* nodep) override {
        if (nodep->access().isWriteOrRW()) m_ok = false;
    }
    void visit(AstNodeCCall* nodep) override { m_ok = false; }
    void visit(AstCMethodHard* nodep) override { m_ok = false; }
    void visit(AstCStmt* nodep) override { m_ok = false; }
    void visit(AstNode* nodep) override {
        if (!m_ok) return;
        if (!nodep->isPure()) {
            m_ok = false;
            return;
        }
        iterateChildrenConst(nodep);
    }

public:
    explicit NoWritePureVisitor(AstNode* nodep) { iterateConst(nodep); }
    bool ok() const { return m_ok; }
};

//######################################################################
// One candidate NBA assignment
struct Candidate final {
    AstAssignDly* m_assignp = nullptr;  // The original NBA
    AstVarScope* m_targetp = nullptr;  // The written variable
    AstNodeExpr* m_rhsp = nullptr;  // The right-hand side
    VscpSet m_reads;  // Variables read by the right-hand side
    uint64_t m_cost = 0;  // Rough instruction count
    uint32_t m_index = 0;  // Source order within the block
    bool m_ok = true;  // False when the target has another writer
};

//######################################################################
// Per-block scan and outline
class OutlineBlock final {
    AstAlways* const m_alwaysp;  // The block being processed
    AstActive* const m_activep;  // Enclosing AstActive
    const std::unordered_map<const AstVarScope*, uint32_t>& m_globalWrites;
    const bool m_transform;  // False for stats-only
    V3SharedTmps& m_tmps;  // Region temporaries, shared across blocks
    VscpSet m_clockTriggers;  // Clock portion of the trigger list
    VscpSet m_blockingWrites;  // Variables written by blocking assignments
    std::vector<Candidate> m_candidates;  // Candidate NBAs
    std::unordered_map<AstVarScope*, uint32_t> m_candidateWrites;  // Candidates per target
    bool m_unsupported = false;  // True when the block cannot be handled
    uint32_t m_blockingWritesCount = 0;  // Number of blocking assignments seen
    uint32_t m_skippedLhs = 0;  // Complex or untracked left-hand sides
    uint32_t m_skippedRhs = 0;  // Unsafe right-hand sides
    std::array<uint32_t, 8> m_rhsFails{};  // RHS rejection reasons
    uint32_t m_totalNbas = 0;  // All NBAs seen in this block
    uint64_t m_totalNbaInstrs = 0;  // Instruction count of all NBA RHS

    void scanList(AstNodeStmt* stmtsp) {
        for (AstNodeStmt* stmtp = stmtsp; stmtp && !m_unsupported;
             stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            scanStmt(stmtp);
        }
    }

    void scanStmt(AstNodeStmt* stmtp) {
        if (VN_IS(stmtp, Comment)) return;
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            scanList(ifp->thensp());
            scanList(ifp->elsesp());
            return;
        }
        if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
            scanList(beginp->stmtsp());
            return;
        }
        if (AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign)) {
            if (VN_IS(assignp, AssignDly)) {
                ++m_totalNbas;
                m_totalNbaInstrs += std::max<uint64_t>(1, assignp->rhsp()->nodeCount());
                collectCandidate(VN_AS(assignp, AssignDly));
            } else {
                ++m_blockingWritesCount;
                LhsWriteVisitor{assignp->lhsp(), m_blockingWrites};
            }
            return;
        }
        if (VN_IS(stmtp, Display) || VN_IS(stmtp, Finish) || VN_IS(stmtp, Stop)) { return; }
        if (AstStmtExpr* const stmtExprp = VN_CAST(stmtp, StmtExpr)) {
            if (NoWritePureVisitor{stmtExprp->exprp()}.ok()) return;
            m_unsupported = true;
            return;
        }
        // Cases, loops, forks, timing control, DPI statements, etc. are not
        // handled by this first implementation.
        m_unsupported = true;
    }

    void collectCandidate(AstAssignDly* assignp) {
        AstVarRef* const lrefp = VN_CAST(assignp->lhsp(), VarRef);
        if (!lrefp || !lrefp->access().isWriteOnly()) {
            ++m_skippedLhs;
            return;
        }
        AstVarScope* const targetp = lrefp->varScopep();
        if (!isComparableVar(targetp) || targetp->varp()->isFuncLocal()) {
            ++m_skippedLhs;
            return;
        }
        Candidate candidate;
        candidate.m_assignp = assignp;
        candidate.m_targetp = targetp;
        candidate.m_rhsp = assignp->rhsp();
        candidate.m_index = static_cast<uint32_t>(m_candidates.size());
        candidate.m_cost = std::max<uint64_t>(1, candidate.m_rhsp->nodeCount());
        RhsVisitor rhsVisitor{candidate.m_rhsp, candidate.m_reads, m_clockTriggers,
                              m_blockingWrites};
        if (!rhsVisitor.ok()) {
            ++m_skippedRhs;
            ++m_rhsFails[static_cast<size_t>(rhsVisitor.failReason())];
            return;
        }
        m_candidates.emplace_back(std::move(candidate));
        ++m_candidateWrites[targetp];
    }

    // Verify that all writes to each target are the candidates collected in
    // this block. This is the single-writer ownership requirement.
    void validateTargets() {
        for (Candidate& candidate : m_candidates) {
            const auto wit = m_globalWrites.find(candidate.m_targetp);
            const uint32_t total = wit == m_globalWrites.end() ? 0 : wit->second;
            const uint32_t here = m_candidateWrites[candidate.m_targetp];
            if (total != here) candidate.m_ok = false;
        }
    }

    struct Component final {
        std::vector<size_t> m_candidates;  // Candidate indices
        uint64_t m_cost = 0;  // Sum of candidate costs
        size_t m_minIndex = std::numeric_limits<size_t>::max();  // First source-order candidate
    };

    struct Region final {
        std::vector<size_t> m_candidates;  // Candidate indices, source order
        uint64_t m_cost = 0;  // Sum of candidate costs
        size_t m_inputs = 0;  // Distinct inputs (for ROI)
    };

    // Hard contractions from GSIM: out-degree 1, in-degree 1, same
    // predecessor set, and same target. Components are kept under the size
    // limit; a component that is too large is not outlined.
    std::vector<Component> buildComponents() const {
        const size_t n = m_candidates.size();
        std::vector<size_t> parent(n);
        std::vector<uint64_t> cost(n);
        for (size_t i = 0; i < n; ++i) {
            parent[i] = i;
            cost[i] = m_candidates[i].m_cost;
        }
        const auto findRoot = [&parent](size_t index) {
            while (parent[index] != index) {
                parent[index] = parent[parent[index]];
                index = parent[index];
            }
            return index;
        };
        const auto unite = [&](size_t ap, size_t bp, uint64_t limit) {
            size_t aRoot = findRoot(ap);
            size_t bRoot = findRoot(bp);
            if (aRoot == bRoot) return true;
            if (cost[aRoot] + cost[bRoot] > limit) return false;
            parent[bRoot] = aRoot;
            cost[aRoot] += cost[bRoot];
            return true;
        };

        // Edges between candidates: candidate reads a variable another
        // candidate writes. Use a set to avoid duplicates.
        std::vector<std::vector<size_t>> neighbours(n);
        std::unordered_map<AstVarScope*, std::vector<size_t>> writers;
        for (size_t i = 0; i < n; ++i) {
            if (!m_candidates[i].m_ok) continue;
            writers[m_candidates[i].m_targetp].emplace_back(i);
        }
        for (size_t i = 0; i < n; ++i) {
            if (!m_candidates[i].m_ok) continue;
            for (AstVarScope* const readp : m_candidates[i].m_reads) {
                const auto it = writers.find(readp);
                if (it == writers.end()) continue;
                for (const size_t j : it->second) {
                    if (j == i) continue;
                    neighbours[i].emplace_back(j);
                    neighbours[j].emplace_back(i);
                }
            }
        }
        for (auto& list : neighbours) {
            std::sort(list.begin(), list.end());
            list.erase(std::unique(list.begin(), list.end()), list.end());
        }

        const uint64_t limit
            = static_cast<uint64_t>(std::max(1, v3Global.opt.optActivityOutlineGroup()));

        // Same target is one ownership unit.
        for (const auto& pair : writers) {
            for (size_t i = 1; i < pair.second.size(); ++i) {
                unite(pair.second.front(), pair.second[i], limit);
            }
        }
        // Out-degree/in-degree one: keep a node with its only neighbour.
        for (size_t i = 0; i < n; ++i) {
            if (!m_candidates[i].m_ok) continue;
            if (neighbours[i].size() == 1) unite(i, neighbours[i].front(), limit);
        }
        // Siblings: identical predecessor sets. Use the sorted neighbour list
        // as the key.
        std::unordered_map<std::string, size_t> siblingMap;
        for (size_t i = 0; i < n; ++i) {
            if (!m_candidates[i].m_ok) continue;
            std::string key;
            for (const size_t j : neighbours[i]) {
                key += std::to_string(j);
                key += ',';
            }
            const auto pair = siblingMap.emplace(key, i);
            if (!pair.second) unite(pair.first->second, i, limit);
        }

        std::unordered_map<size_t, Component> components;
        for (size_t i = 0; i < n; ++i) {
            if (!m_candidates[i].m_ok) continue;
            Component& component = components[findRoot(i)];
            component.m_candidates.emplace_back(i);
            component.m_cost += m_candidates[i].m_cost;
            component.m_minIndex = std::min(component.m_minIndex, i);
        }
        std::vector<Component> result;
        for (auto& pair : components) {
            Component& component = pair.second;
            // A component is atomic. If it already exceeds the region limit,
            // there is no feasible partition containing it, so leave it alone.
            if (component.m_cost > limit) continue;
            std::sort(component.m_candidates.begin(), component.m_candidates.end());
            result.emplace_back(std::move(component));
        }
        std::sort(result.begin(), result.end(), [](const Component& ap, const Component& bp) {
            return ap.m_minIndex < bp.m_minIndex;
        });
        return result;
    }

    // Dynamic program over the contracted components. Minimizes the number of
    // graph edges crossing region boundaries, plus a small per-region penalty,
    // within the maximum region cost.
    std::vector<Region> partitionComponents(const std::vector<Component>& components) const {
        const size_t n = components.size();
        if (n == 0) return {};
        const uint64_t limit
            = static_cast<uint64_t>(std::max(1, v3Global.opt.optActivityOutlineGroup()));

        // Map candidate -> component index.
        std::vector<size_t> candidateComp(m_candidates.size(), n);
        for (size_t i = 0; i < n; ++i) {
            for (const size_t candidate : components[i].m_candidates) {
                candidateComp[candidate] = i;
            }
        }
        // Boundary crossing counts between components.
        std::vector<int64_t> diff(n + 2, 0);
        std::unordered_map<AstVarScope*, std::vector<size_t>> writers;
        for (size_t i = 0; i < m_candidates.size(); ++i) {
            if (!m_candidates[i].m_ok) continue;
            writers[m_candidates[i].m_targetp].emplace_back(i);
        }
        for (size_t i = 0; i < m_candidates.size(); ++i) {
            if (!m_candidates[i].m_ok) continue;
            for (AstVarScope* const readp : m_candidates[i].m_reads) {
                const auto it = writers.find(readp);
                if (it == writers.end()) continue;
                for (const size_t j : it->second) {
                    size_t a = candidateComp[i];
                    size_t b = candidateComp[j];
                    if (a == b) continue;
                    if (a > b) std::swap(a, b);
                    ++diff[a + 1];
                    --diff[b + 1];
                }
            }
        }
        std::vector<int64_t> cross(n + 1, 0);
        int64_t running = 0;
        for (size_t i = 1; i <= n; ++i) {
            running += diff[i];
            cross[i] = running;
        }

        const uint64_t inf = std::numeric_limits<uint64_t>::max() / 4;
        std::vector<uint64_t> best(n + 1, inf);
        std::vector<size_t> prev(n + 1, 0);
        best[0] = 0;
        for (size_t i = 0; i < n; ++i) {
            if (best[i] == inf) continue;
            uint64_t cost = 0;
            for (size_t j = i + 1; j <= n; ++j) {
                cost += components[j - 1].m_cost;
                if (cost > limit) break;
                // Boundaries strictly inside (i, j) are cut.
                const int64_t cuts = cross[j - 1] - cross[i];
                const uint64_t candidate = best[i] + static_cast<uint64_t>(cuts) + 1;
                if (candidate < best[j]) {
                    best[j] = candidate;
                    prev[j] = i;
                }
            }
        }
        UASSERT_OBJ(best[n] != inf, m_alwaysp, "No feasible outline partition");

        std::vector<Region> regions;
        size_t end = n;
        while (end > 0) {
            const size_t begin = prev[end];
            Region region;
            for (size_t i = begin; i < end; ++i) {
                for (const size_t candidate : components[i].m_candidates) {
                    region.m_candidates.emplace_back(candidate);
                    region.m_cost += m_candidates[candidate].m_cost;
                }
            }
            std::sort(region.m_candidates.begin(), region.m_candidates.end());
            VscpSet inputs;
            for (const size_t candidate : region.m_candidates) {
                inputs.insert(m_candidates[candidate].m_reads.begin(),
                              m_candidates[candidate].m_reads.end());
            }
            region.m_inputs = inputs.size();
            regions.emplace_back(std::move(region));
            end = begin;
        }
        std::reverse(regions.begin(), regions.end());
        return regions;
    }

    bool regionWorthwhile(const Region& region) const {
        // A region is only useful if the work it saves can pay for the input
        // comparison. Be deliberately conservative; M0/M1 are about not
        // regressing.
        const uint64_t gateCost = 2 * region.m_inputs + 4;
        constexpr uint64_t minInstrs = 8;
        constexpr uint64_t roiMargin = 1;
        return region.m_cost >= minInstrs && region.m_cost >= roiMargin * gateCost;
    }

    void transformRegion(const Region& region) {
        FileLine* const flp = m_alwaysp->fileline();
        AstNodeStmt* calcStmtsp = nullptr;
        for (const size_t index : region.m_candidates) {
            Candidate& candidate = m_candidates[index];
            AstVar* const targetVarp = candidate.m_targetp->varp();
            AstVarScope* const tempVscp = m_tmps.make(
                flp, candidate.m_targetp->scopep(), targetVarp->dtypep(), targetVarp->shortName());
            tempVscp->varp()->isInternal(true);
            tempVscp->varp()->noReset(true);
            tempVscp->varp()->trace(false);
            AstNodeExpr* const rhsp = candidate.m_rhsp->unlinkFrBack();
            calcStmtsp = AstNode::addNext(
                calcStmtsp,
                new AstAssign{flp, new AstVarRef{flp, tempVscp, VAccess::WRITE}, rhsp});
            candidate.m_assignp->rhsp(new AstVarRef{flp, tempVscp, VAccess::READ});
        }
        AstAlways* const calcAlwaysp
            = new AstAlways{flp, m_alwaysp->keyword(), nullptr, calcStmtsp};
        calcAlwaysp->activityNext(true);
        calcAlwaysp->activityOutline(true);
        m_activep->addProcsp(calcAlwaysp);
    }

public:
    OutlineBlock(AstAlways* alwaysp, AstActive* activep,
                 const std::unordered_map<const AstVarScope*, uint32_t>& globalWrites,
                 V3SharedTmps& tmps, bool transform)
        : m_alwaysp{alwaysp}
        , m_activep{activep}
        , m_globalWrites{globalWrites}
        , m_transform{transform}
        , m_tmps{tmps} {}

    void apply() {
        if (m_alwaysp->activityNext()) return;
        if (AstSenItem* const firstp = m_activep->sentreep()->sensesp()) {
            TriggerVisitor{firstp->sensp(), m_clockTriggers};
        }
        scanList(m_alwaysp->stmtsp());
        s_candidates += m_candidates.size();
        for (const Candidate& candidate : m_candidates) s_candidateInstrs += candidate.m_cost;
        s_totalNbas += m_totalNbas;
        s_totalNbaInstrs += m_totalNbaInstrs;
        s_blockingAssigns += m_blockingWritesCount;
        s_skippedLhs += m_skippedLhs;
        s_skippedRhs += m_skippedRhs;
        for (size_t i = 0; i < m_rhsFails.size(); ++i) s_rhsFails[i] += m_rhsFails[i];
        if (m_unsupported) {
            ++s_blockedUnsupported;
            return;
        }
        if (m_candidates.empty()) return;
        validateTargets();
        const std::vector<Component> components = buildComponents();
        const std::vector<Region> regions = partitionComponents(components);
        for (const Region& region : regions) {
            if (!regionWorthwhile(region)) {
                ++s_skippedRoi;
                continue;
            }
            ++s_regions;
            for (const size_t index : region.m_candidates) {
                if (!m_candidates[index].m_ok) continue;
                ++s_outlinedNbas;
                s_outlinedInstrs += m_candidates[index].m_cost;
            }
            if (m_transform) transformRegion(region);
        }
    }

    // Statistics accumulated across blocks
    static uint64_t s_blocks;
    static uint64_t s_blockedUnsupported;
    static uint64_t s_totalNbas;
    static uint64_t s_totalNbaInstrs;
    static uint64_t s_candidates;
    static uint64_t s_candidateInstrs;
    static uint64_t s_regions;
    static uint64_t s_outlinedNbas;
    static uint64_t s_outlinedInstrs;
    static uint64_t s_skippedRoi;
    static uint64_t s_skippedLhs;
    static uint64_t s_skippedRhs;
    static std::array<uint64_t, 8> s_rhsFails;
    static uint64_t s_blockingAssigns;

    static void addStats() {
        V3Stats::addStat("ActivityOutline, Blocks scanned", s_blocks);
        V3Stats::addStat("ActivityOutline, Blocks unsupported", s_blockedUnsupported);
        V3Stats::addStat("ActivityOutline, NBAs seen", s_totalNbas);
        V3Stats::addStat("ActivityOutline, NBA RHS instrs", s_totalNbaInstrs);
        V3Stats::addStat("ActivityOutline, NBA candidates", s_candidates);
        V3Stats::addStat("ActivityOutline, Candidate instrs", s_candidateInstrs);
        V3Stats::addStat("ActivityOutline, Regions", s_regions);
        V3Stats::addStat("ActivityOutline, Outlined NBAs", s_outlinedNbas);
        V3Stats::addStat("ActivityOutline, Outlined instrs", s_outlinedInstrs);
        V3Stats::addStat("ActivityOutline, Skipped (ROI)", s_skippedRoi);
        V3Stats::addStat("ActivityOutline, Skipped (LHS)", s_skippedLhs);
        V3Stats::addStat("ActivityOutline, Skipped (RHS)", s_skippedRhs);
        V3Stats::addStat("ActivityOutline, RHS fail (access)", s_rhsFails[1]);
        V3Stats::addStat("ActivityOutline, RHS fail (local)", s_rhsFails[2]);
        V3Stats::addStat("ActivityOutline, RHS fail (trigger)", s_rhsFails[3]);
        V3Stats::addStat("ActivityOutline, RHS fail (blocking)", s_rhsFails[4]);
        V3Stats::addStat("ActivityOutline, RHS fail (type)", s_rhsFails[5]);
        V3Stats::addStat("ActivityOutline, RHS fail (external)", s_rhsFails[6]);
        V3Stats::addStat("ActivityOutline, RHS fail (impure)", s_rhsFails[7]);
        V3Stats::addStat("ActivityOutline, Blocking assignments", s_blockingAssigns);
    }
};

uint64_t OutlineBlock::s_blocks = 0;
uint64_t OutlineBlock::s_blockedUnsupported = 0;
uint64_t OutlineBlock::s_totalNbas = 0;
uint64_t OutlineBlock::s_totalNbaInstrs = 0;
uint64_t OutlineBlock::s_candidates = 0;
uint64_t OutlineBlock::s_candidateInstrs = 0;
uint64_t OutlineBlock::s_regions = 0;
uint64_t OutlineBlock::s_outlinedNbas = 0;
uint64_t OutlineBlock::s_outlinedInstrs = 0;
uint64_t OutlineBlock::s_skippedRoi = 0;
uint64_t OutlineBlock::s_skippedLhs = 0;
uint64_t OutlineBlock::s_skippedRhs = 0;
std::array<uint64_t, 8> OutlineBlock::s_rhsFails{};
uint64_t OutlineBlock::s_blockingAssigns = 0;

//######################################################################
// Combinational region marking
//
// The first round showed that NBA right-hand sides are only a small part of
// the total design cost. Combinational always blocks are the larger target.
// Unlike the NBA case, no statements need to move: an eligible block already
// is a region, so just mark it and let V3Order/V3Activity emit and gate it.

class CombAccessVisitor final : public VNVisitorConst {
    VscpSet& m_reads;  // Variables read by the block
    VscpSet& m_writes;  // Variables written by the block
    std::unordered_map<AstVarScope*, uint32_t>& m_writeCounts;  // Writes per target
    bool m_ok = true;

    void visit(AstNodeVarRef* nodep) override {
        AstVarScope* const vscp = nodep->varScopep();
        if (!vscp || vscp->varp()->isFuncLocal()) {
            m_ok = false;
            return;
        }
        if (nodep->access().isWriteOrRW()) {
            m_writes.emplace(vscp);
            ++m_writeCounts[vscp];
        }
        if (nodep->access().isReadOrRW()) m_reads.emplace(vscp);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    CombAccessVisitor(AstNode* nodep, VscpSet& reads, VscpSet& writes,
                      std::unordered_map<AstVarScope*, uint32_t>& writeCounts)
        : m_reads{reads}
        , m_writes{writes}
        , m_writeCounts{writeCounts} {
        iterateConst(nodep);
    }
    bool ok() const { return m_ok; }
};

class CombImpureVisitor final : public VNVisitorConst {
    bool m_impure = false;

    void visit(AstNodeCCall* nodep) override { m_impure = true; }
    void visit(AstCMethodHard* nodep) override { m_impure = true; }
    void visit(AstCStmt* nodep) override { m_impure = true; }
    void visit(AstFuncRef* nodep) override { m_impure = true; }
    void visit(AstRand* nodep) override { m_impure = true; }
    void visit(AstRandRNG* nodep) override { m_impure = true; }
    void visit(AstTime* nodep) override { m_impure = true; }
    void visit(AstFork* nodep) override { m_impure = true; }
    void visit(AstLoop* nodep) override { m_impure = true; }
    void visit(AstForeach* nodep) override { m_impure = true; }
    void visit(AstRepeat* nodep) override { m_impure = true; }
    void visit(AstDisable* nodep) override { m_impure = true; }
    void visit(AstRandCase* nodep) override { m_impure = true; }
    void visit(AstRandSequence* nodep) override { m_impure = true; }
    void visit(AstNode* nodep) override {
        if (m_impure) return;
        if (nodep->isTimingControl() || nodep->isOutputter()) {
            m_impure = true;
            return;
        }
        iterateChildrenConst(nodep);
    }

public:
    explicit CombImpureVisitor(AstNode* nodep) { iterateConst(nodep); }
    bool impure() const { return m_impure; }
};

class ClockedWriteVisitor final : public VNVisitorConst {
    VscpSet& m_writes;  // Variables written by clocked processes

    void visit(AstActive* nodep) override {
        if (!nodep->sentreep() || !nodep->sentreep()->hasClocked()) return;
        for (AstNodeProcedure* procp = nodep->procsp(); procp;
             procp = VN_AS(procp->nextp(), NodeProcedure)) {
            procp->foreach([this](const AstNodeVarRef* refp) {
                if (refp->access().isWriteOrRW()) m_writes.emplace(refp->varScopep());
            });
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ClockedWriteVisitor(AstNetlist* nodep, VscpSet& writes)
        : m_writes{writes} {
        iterateConst(nodep);
    }
};

class CombBlockMarker final {
    AstAlways* const m_alwaysp;  // Block to consider
    const std::unordered_map<const AstVarScope*, uint32_t>& m_globalWrites;
    const VscpSet& m_clockedWrites;  // Registers written by clocked logic
    const uint32_t m_minInstrs;

public:
    CombBlockMarker(AstAlways* alwaysp,
                    const std::unordered_map<const AstVarScope*, uint32_t>& globalWrites,
                    const VscpSet& clockedWrites, uint32_t minInstrs)
        : m_alwaysp{alwaysp}
        , m_globalWrites{globalWrites}
        , m_clockedWrites{clockedWrites}
        , m_minInstrs{minInstrs} {}

    bool apply() {
        AstNodeStmt* const stmtsp = m_alwaysp->stmtsp();
        if (!stmtsp) return false;
        if (m_alwaysp->activityNext() || m_alwaysp->activityOutline()) return false;

        VscpSet reads;
        VscpSet writes;
        std::unordered_map<AstVarScope*, uint32_t> writeCounts;
        CombAccessVisitor accessVisitor{stmtsp, reads, writes, writeCounts};
        if (!accessVisitor.ok() || reads.empty() || writes.empty()) return false;
        if (CombImpureVisitor{stmtsp}.impure()) return false;
        // Delayed assignments mean this is not a pure combinational block.
        bool hasDly = false;
        stmtsp->foreach([&hasDly](const AstAssignDly*) { hasDly = true; });
        if (hasDly) return false;

        for (AstVarScope* const vscp : reads) {
            if (!isComparableVar(vscp)) return false;
            // Clocked-stage cones: inputs must be registers written by clocked
            // logic, or primary input ports (stable during one eval).
            if (!m_clockedWrites.count(vscp) && !vscp->varp()->isPrimaryInish()) return false;
        }
        for (AstVarScope* const vscp : writes) {
            if (!isComparableVar(vscp)) return false;
            // A value that is read and written in the same block is a local
            // temporary or a combinational loop; leave those alone.
            if (reads.count(vscp)) return false;
            const auto wit = m_globalWrites.find(vscp);
            const uint32_t total = wit == m_globalWrites.end() ? 0 : wit->second;
            const auto bit = writeCounts.find(vscp);
            const uint32_t here = bit == writeCounts.end() ? 0 : bit->second;
            if (total != here) return false;
        }
        if (static_cast<uint32_t>(stmtsp->nodeCount()) < m_minInstrs) return false;

        m_alwaysp->activityNext(true);
        m_alwaysp->activityOutline(true);
        return true;
    }
};

class CombMarkVisitor final : public VNVisitor {
    const std::unordered_map<const AstVarScope*, uint32_t>& m_globalWrites;
    const VscpSet& m_clockedWrites;
    const uint32_t m_minInstrs;

    void visit(AstActive* nodep) override {
        // Only pure combinational processes. Hybrid logic is part of breaking
        // combinational loops and must keep its scheduled convergence path.
        if (!nodep->sentreep()) return;
        const AstSenTree* const sentreep = nodep->sentreep();
        if (sentreep->hasClocked() || sentreep->hasHybrid() || !sentreep->hasCombo()) return;
        std::vector<AstAlways*> alwaysps;
        for (AstNodeProcedure* procp = nodep->procsp(); procp;
             procp = VN_AS(procp->nextp(), NodeProcedure)) {
            if (AstAlways* const alwaysp = VN_CAST(procp, Always)) alwaysps.emplace_back(alwaysp);
        }
        for (AstAlways* const alwaysp : alwaysps) {
            if (alwaysp->keyword() != VAlwaysKwd::ALWAYS
                && alwaysp->keyword() != VAlwaysKwd::ALWAYS_COMB
                && alwaysp->keyword() != VAlwaysKwd::ALWAYS_STAR
                && alwaysp->keyword() != VAlwaysKwd::CONT_ASSIGN) {
                continue;
            }
            ++s_blocks;
            CombBlockMarker marker{alwaysp, m_globalWrites, m_clockedWrites, m_minInstrs};
            if (marker.apply()) {
                ++s_marked;
                s_markedInstrs += alwaysp->stmtsp()->nodeCount();
            }
        }
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    static uint64_t s_blocks;
    static uint64_t s_marked;
    static uint64_t s_markedInstrs;

    CombMarkVisitor(AstNetlist* nodep,
                    const std::unordered_map<const AstVarScope*, uint32_t>& globalWrites,
                    const VscpSet& clockedWrites, uint32_t minInstrs)
        : m_globalWrites{globalWrites}
        , m_clockedWrites{clockedWrites}
        , m_minInstrs{minInstrs} {
        iterate(nodep);
    }
};

uint64_t CombMarkVisitor::s_blocks = 0;
uint64_t CombMarkVisitor::s_marked = 0;
uint64_t CombMarkVisitor::s_markedInstrs = 0;

//######################################################################
// Netlist visitor
class OutlineVisitor final : public VNVisitor {
    const std::unordered_map<const AstVarScope*, uint32_t>& m_globalWrites;
    const bool m_transform;
    V3SharedTmps m_tmps{"__VactOut", VVarType::MODULETEMP};  // Region temporaries

    void visit(AstActive* nodep) override {
        if (!nodep->sentreep() || !nodep->sentreep()->hasClocked()) {
            iterateChildren(nodep);
            return;
        }
        // Collect first; the pass may add new AstAlways nodes.
        std::vector<AstAlways*> alwaysps;
        for (AstNodeProcedure* procp = nodep->procsp(); procp;
             procp = VN_AS(procp->nextp(), NodeProcedure)) {
            if (AstAlways* const alwaysp = VN_CAST(procp, Always)) alwaysps.emplace_back(alwaysp);
        }
        for (AstAlways* const alwaysp : alwaysps) {
            if (alwaysp->keyword() != VAlwaysKwd::ALWAYS
                && alwaysp->keyword() != VAlwaysKwd::ALWAYS_FF) {
                continue;
            }
            OutlineBlock block{alwaysp, nodep, m_globalWrites, m_tmps, m_transform};
            ++OutlineBlock::s_blocks;
            block.apply();
        }
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    OutlineVisitor(AstNetlist* nodep,
                   const std::unordered_map<const AstVarScope*, uint32_t>& globalWrites,
                   bool transform)
        : m_globalWrites{globalWrites}
        , m_transform{transform} {
        iterate(nodep);
    }
};

}  // namespace

void V3ActivityOutline::outlineAll(AstNetlist* nodep) {
    if (!v3Global.opt.optActivityOutline() && !v3Global.opt.optActivityOutlineStats()) return;
    // The first implementation is serial-only. Enabling it in the MTask
    // partitioner needs per-region ownership/happens-before metadata that the
    // current prototype does not carry, so leave multi-threaded builds
    // completely unchanged.
    if (v3Global.opt.mtasks()) {
        UINFO(1, "ActivityOutline: skipped for multi-threaded build");
        return;
    }
    UINFO(2, __FUNCTION__ << ":");
    std::unordered_map<const AstVarScope*, uint32_t> globalWrites;
    WriteCountVisitor{nodep, globalWrites};
    const bool transform = v3Global.opt.optActivityOutline() && v3Global.opt.optActivity();
    OutlineVisitor{nodep, globalWrites, transform};
    OutlineBlock::addStats();
    V3Global::dumpCheckGlobalTree("activity_outline", 0, dumpTreeEitherLevel() >= 6);
}

void V3ActivityOutline::combAll(AstNetlist* nodep) {
    if (!v3Global.opt.optActivityComb() || !v3Global.opt.optActivity()) return;
    // Serial only for now; the MTask partitioner has no region ownership
    // metadata for combinational blocks.
    if (v3Global.opt.mtasks()) {
        UINFO(1, "ActivityComb: skipped for multi-threaded build");
        return;
    }
    UINFO(2, __FUNCTION__ << ":");
    std::unordered_map<const AstVarScope*, uint32_t> globalWrites;
    WriteCountVisitor{nodep, globalWrites};
    VscpSet clockedWrites;
    ClockedWriteVisitor{nodep, clockedWrites};
    CombMarkVisitor{nodep, globalWrites, clockedWrites,
                    static_cast<uint32_t>(v3Global.opt.optActivityCombMin())};
    V3Stats::addStat("ActivityComb, Blocks scanned", CombMarkVisitor::s_blocks);
    V3Stats::addStat("ActivityComb, Marked blocks", CombMarkVisitor::s_marked);
    V3Stats::addStat("ActivityComb, Marked instrs", CombMarkVisitor::s_markedInstrs);
    V3Global::dumpCheckGlobalTree("activity_comb", 0, dumpTreeEitherLevel() >= 6);
}
