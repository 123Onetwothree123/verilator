// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Dataflow based optimization of combinational logic
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
//
// High level entry points from Ast world to the DFG optimizer.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3DfgOptimizer.h"

#include "V3Dfg.h"
#include "V3DfgPasses.h"
#include "V3Error.h"
#include "V3Stats.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VscpSet = std::unordered_set<AstVarScope*>;

//######################################################################
// FF-boundary activity regions
//
// A region is a connected set of driven DFG variables. Leaves are variables
// with no driver in the DFG (register state / primary inputs) or DfgPrev
// vertices. The region is emitted as one AstAlways per AstScope, so it becomes
// one V3Order logic vertex / one V3Activity input-gated group.

class DfgConeMarker final {
    struct DepInfo final {
        std::vector<DfgVertexVar*> m_vars;  // Driven variables referenced by the expression
        std::vector<AstVarScope*> m_leaves;  // Undriven variables / DfgPrev
        uint32_t m_ops = 0;  // Operation vertices in the expression
        bool m_ok = true;  // False for unsupported constructs
        bool m_hasPrev = false;  // Depends on a previous-evaluation value (cycle cut)
    };

    DfgGraph& m_dfg;  // Graph being marked
    const VscpSet& m_triggerVars;  // Variables used in sensitivity lists
    std::unordered_map<const DfgVertex*, DepInfo> m_memo;  // Per-vertex dependency cache
    std::unordered_map<DfgVertexVar*, std::vector<DfgVertexVar*>> m_directDeps;
    std::unordered_set<const DfgVertexVar*> m_triggerFanin;  // Vars feeding a trigger

    static uint64_t s_regions;  // Marked regions
    static uint64_t s_vars;  // Marked driven variables
    static uint64_t s_ops;  // Marked operation vertices

    const DepInfo& depsOf(const DfgVertex* vtxp) {
        const auto it = m_memo.find(vtxp);
        if (it != m_memo.end()) return it->second;
        DepInfo info;
        if (const DfgVertexVar* const varp = vtxp->cast<DfgVertexVar>()) {
            if (varp->srcp()) {
                info.m_vars.emplace_back(const_cast<DfgVertexVar*>(varp));
            } else {
                info.m_leaves.emplace_back(varp->vscp());
            }
        } else if (const DfgPrev* const prevp = vtxp->cast<DfgPrev>()) {
            info.m_leaves.emplace_back(prevp->vscp());
            info.m_hasPrev = true;
        } else if (!vtxp->is<DfgConst>()) {
            if (vtxp->is<DfgLogic>() || vtxp->is<DfgUnresolved>() || vtxp->isArray()
                || vtxp->unsafe()) {
                info.m_ok = false;
            } else {
                ++info.m_ops;
                for (size_t i = 0; i < vtxp->nInputs(); ++i) {
                    const DfgVertex* const srcp = vtxp->inputp(i);
                    if (!srcp) continue;
                    const DepInfo& child = depsOf(srcp);
                    if (!child.m_ok) info.m_ok = false;
                    if (child.m_hasPrev) info.m_hasPrev = true;
                    info.m_vars.insert(info.m_vars.end(), child.m_vars.begin(),
                                       child.m_vars.end());
                    info.m_leaves.insert(info.m_leaves.end(), child.m_leaves.begin(),
                                         child.m_leaves.end());
                    info.m_ops += child.m_ops;
                }
            }
        }
        return m_memo.emplace(vtxp, std::move(info)).first->second;
    }

    static AstScope* scopeOf(const DfgVertexVar* varp) { return varp->vscp()->scopep(); }

    void markComponent(const std::vector<DfgVertexVar*>& vars, int region) {
        // Ownership/scope/trigger checks
        AstScope* const scopep = scopeOf(vars.front());
        std::unordered_set<AstVarScope*> written;
        for (const DfgVertexVar* const varp : vars) {
            if (m_triggerFanin.count(varp)) return;
            if (varp->isVolatile()) return;
            if (scopeOf(varp) != scopep) return;
            if (m_triggerVars.count(varp->vscp())) return;
            // One driver per variable, otherwise merging into one process
            // would change the relative order of the drivers.
            if (!written.emplace(varp->vscp()).second) return;
        }
        std::unordered_set<AstVarScope*> leaves;
        for (DfgVertexVar* const varp : vars) {
            if (!varp->srcp()) continue;
            const auto it = m_directDeps.find(varp);
            if (it == m_directDeps.end()) continue;
            for (DfgVertexVar* const dep : it->second) {
                if (dep->srcp()) {
                    // Must be in this component, otherwise union-find is broken
                    if (!std::count(vars.begin(), vars.end(), dep)) return;
                } else {
                    leaves.emplace(dep->vscp());
                }
            }
            const DepInfo& info = depsOf(varp->srcp());
            // A DfgPrev is a cycle cut. Such a cone needs the settle loop to
            // converge, so it must not be removed from settle and gated.
            if (info.m_hasPrev) return;
            for (AstVarScope* const leaf : info.m_leaves) leaves.emplace(leaf);
        }
        for (AstVarScope* const leaf : leaves) {
            if (leaf->scopep() != scopep) return;
        }

        // Topological rank for assignment order within the generated AstAlways
        std::unordered_map<const DfgVertexVar*, uint32_t> ranks;
        const auto rankOf = [&](const DfgVertexVar* varp, auto&& self) -> uint32_t {
            const auto it = ranks.find(varp);
            if (it != ranks.end()) return it->second;
            uint32_t rank = 0;
            const auto depIt = m_directDeps.find(const_cast<DfgVertexVar*>(varp));
            if (depIt != m_directDeps.end()) {
                for (const DfgVertexVar* const dep : depIt->second) {
                    if (!dep->srcp()) continue;
                    if (!std::count(vars.begin(), vars.end(), dep)) continue;
                    rank = std::max(rank, self(dep, self) + 1);
                }
            }
            ranks.emplace(varp, rank);
            return rank;
        };
        for (DfgVertexVar* const varp : vars) rankOf(varp, rankOf);

        for (DfgVertexVar* const varp : vars) {
            varp->activityRegion(region);
            varp->activityRank(ranks.at(varp));
        }
        ++s_regions;
        s_vars += vars.size();
        // Count operations once per region, approximately. Shared subgraphs
        // are over-counted across variables, which is fine for the size filter.
        for (DfgVertexVar* const varp : vars) {
            if (varp->srcp()) s_ops += depsOf(varp->srcp()).m_ops;
        }
    }

public:
    DfgConeMarker(DfgGraph& dfg, const VscpSet& triggerVars)
        : m_dfg{dfg}
        , m_triggerVars{triggerVars} {}

    void apply() {
        // Collect driven variables and union those connected through drivers
        std::vector<DfgVertexVar*> drivenVars;
        std::unordered_map<DfgVertexVar*, size_t> index;
        for (DfgVertexVar& varp : m_dfg.varVertices()) {
            if (!varp.srcp()) continue;
            index.emplace(&varp, drivenVars.size());
            drivenVars.emplace_back(&varp);
        }
        if (drivenVars.empty()) return;

        std::vector<size_t> parent(drivenVars.size());
        std::vector<uint64_t> cost(drivenVars.size(), 1);
        for (size_t i = 0; i < parent.size(); ++i) parent[i] = i;
        const auto findRoot = [&parent](size_t i) {
            while (parent[i] != i) {
                parent[i] = parent[parent[i]];
                i = parent[i];
            }
            return i;
        };
        const auto unite = [&](size_t a, size_t b) {
            a = findRoot(a);
            b = findRoot(b);
            if (a == b) return;
            parent[b] = a;
            cost[a] += cost[b];
        };

        for (size_t i = 0; i < drivenVars.size(); ++i) {
            DfgVertexVar* const varp = drivenVars[i];
            const DepInfo& info = depsOf(varp->srcp());
            if (!info.m_ok) continue;
            std::vector<DfgVertexVar*> direct;
            for (DfgVertexVar* const dep : info.m_vars) {
                const auto it = index.find(dep);
                if (it == index.end()) continue;
                unite(i, it->second);
                direct.emplace_back(dep);
            }
            m_directDeps.emplace(varp, std::move(direct));
        }

        // Variables whose cone feeds any clocked/hybrid sensitivity. Gating a
        // clock/reset path would starve trigger evaluation.
        std::unordered_map<const DfgVertexVar*, std::vector<const DfgVertexVar*>> consumers;
        for (const auto& pair : m_directDeps) {
            for (const DfgVertexVar* const dep : pair.second)
                consumers[dep].emplace_back(pair.first);
        }
        std::vector<const DfgVertexVar*> faninQueue;
        for (const DfgVertexVar& varp : m_dfg.varVertices()) {
            if (varp.srcp() && m_triggerVars.count(varp.vscp())) {
                faninQueue.emplace_back(&varp);
            }
        }
        for (size_t i = 0; i < faninQueue.size(); ++i) {
            const DfgVertexVar* const varp = faninQueue[i];
            if (!m_triggerFanin.emplace(varp).second) continue;
            const auto it = consumers.find(varp);
            if (it == consumers.end()) continue;
            faninQueue.insert(faninQueue.end(), it->second.begin(), it->second.end());
        }

        std::unordered_map<size_t, std::vector<DfgVertexVar*>> components;
        for (size_t i = 0; i < drivenVars.size(); ++i) {
            components[findRoot(i)].emplace_back(drivenVars[i]);
        }

        const size_t maxVars = static_cast<size_t>(std::max(1, v3Global.opt.optActivityConeMax()));
        int region = 0;
        for (const auto& pair : components) {
            const std::vector<DfgVertexVar*>& vars = pair.second;
            if (vars.empty() || vars.size() > maxVars) continue;
            // A complete cone needs some real logic, not just a rename.
            uint32_t ops = 0;
            bool supported = true;
            for (DfgVertexVar* const varp : vars) {
                if (varp->isArray()) {
                    supported = false;
                    break;
                }
                if (varp->srcp()) {
                    const DepInfo& info = depsOf(varp->srcp());
                    if (!info.m_ok) {
                        supported = false;
                        break;
                    }
                    ops += info.m_ops;
                }
            }
            if (!supported || ops < 8) continue;
            ++region;
            markComponent(vars, region);
        }
        V3Stats::addStat("ActivityCone, Regions", s_regions);
        V3Stats::addStat("ActivityCone, Marked variables", s_vars);
        V3Stats::addStat("ActivityCone, Marked operations", s_ops);
    }
};

uint64_t DfgConeMarker::s_regions = 0;
uint64_t DfgConeMarker::s_vars = 0;
uint64_t DfgConeMarker::s_ops = 0;

//######################################################################
// Collect variables referenced from sensitivity lists
class TriggerVarVisitor final : public VNVisitorConst {
    VscpSet& m_vars;
    AstSenTree* m_treep = nullptr;

    void visit(AstSenTree* nodep) override {
        if (!nodep->sensesp()) return;
        VL_RESTORER(m_treep);
        m_treep = nodep;
        // Only clocked/hybrid sensitivities are triggers for the settle rule.
        // A pure combinational sensitivity that mentions an output does not
        // consume the output as a clock/trigger.
        if (nodep->hasClocked() || nodep->hasHybrid()) iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (!m_treep) return;
        if (nodep->access().isReadOrRW()) m_vars.emplace(nodep->varScopep());
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    TriggerVarVisitor(AstNetlist* nodep, VscpSet& vars)
        : m_vars{vars} {
        iterateConst(nodep);
    }
};

//######################################################################
// Clear region marks that write values consumed by clocked/hybrid logic.
// Such values are on a trigger/clock path and must not be gated.

class ClockedReadVisitor final : public VNVisitorConst {
    VscpSet& m_reads;

    void visit(AstActive* nodep) override {
        if (!nodep->sentreep()) return;
        if (!nodep->sentreep()->hasClocked() && !nodep->sentreep()->hasHybrid()) return;
        nodep->foreach([this](const AstVarRef* refp) {
            if (refp->access().isReadOrRW()) m_reads.emplace(refp->varScopep());
        });
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ClockedReadVisitor(AstNetlist* nodep, VscpSet& reads)
        : m_reads{reads} {
        iterateConst(nodep);
    }
};

class ClearUnsafeRegionsVisitor final : public VNVisitor {
    const VscpSet& m_clockedReads;
    uint64_t m_cleared = 0;

    void visit(AstAlways* nodep) override {
        if (!nodep->activityRegion()) {
            iterateChildren(nodep);
            return;
        }
        bool unsafe = false;
        nodep->foreach([this, &unsafe](const AstVarRef* refp) {
            if (refp->access().isWriteOrRW() && m_clockedReads.count(refp->varScopep())) {
                unsafe = true;
            }
        });
        if (unsafe) {
            nodep->activityRegion(0);
            nodep->activityNext(false);
            nodep->activityOutline(false);
            ++m_cleared;
        }
        iterateChildren(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    ClearUnsafeRegionsVisitor(AstNetlist* nodep, const VscpSet& clockedReads)
        : m_clockedReads{clockedReads} {
        iterate(nodep);
    }
    uint64_t cleared() const { return m_cleared; }
};

}  // namespace

class DataflowOptimize final {
    // NODE STATE
    // AstVar::user1 -> int, used as a bit-field
    // - bit0: Read via AstMemberRef (virtual interface)
    // - bit1: Written via AstMemberRef (virtual interface)
    // AstVarScope::user1 -> int, used as a bit-field
    // - bit0: Read via AstVarXRef (hierarchical reference)
    // - bit1: Written via AstVarXRef (hierarchical reference)
    // - bit2: Read by logic in same module/netlist not represented in DFG
    // - bit3: Written by logic in same module/netlist not represented in DFG
    // - bit4: Has READWRITE references
    // - bit5: Has DfgPrev instance
    // - bit31-6: Reference count, how many DfgVertexVar represent this variable
    //
    // AstNode::user2/user3/user4 can be used by various DFG algorithms
    const VNUser1InUse m_user1InUse;

    // STATE
    V3DfgContext m_ctx;  // The context holding values that need to persist across multiple graphs

    void endOfStage(const std::string& name) {
        if (VL_UNLIKELY(v3Global.opt.stats())) V3Stats::statsStage("dfg-" + name);
    }

    void endOfStage(const std::string& name, const DfgGraph& dfg,
                    const std::vector<std::unique_ptr<DfgGraph>>& componentps) {
        // Dump the graphs for debugging
        if (VL_UNLIKELY(dumpDfgLevel() >= 5)) {
            if (dfg.size() > 0) dfg.dumpDotFilePrefixed(name);
            for (const std::unique_ptr<DfgGraph>& componentp : componentps) {
                if (componentp->size() > 0) componentp->dumpDotFilePrefixed(name);
            }
        }
        // Type check the graphs
        if (VL_UNLIKELY(v3Global.opt.debugCheck())) {
            V3DfgPasses::typeCheck(dfg);
            for (const std::unique_ptr<DfgGraph>& componentp : componentps) {
                V3DfgPasses::typeCheck(*componentp);
            }
        }
        // Dump stage stats
        endOfStage(name);
    }

    // Mark variables with external references
    void markExternallyReferencedVariables(AstNetlist* netlistp) {
        std::vector<AstVarScope*> ifaceVscps;  // Variables in interfaces
        netlistp->foreach([&](AstNode* nodep) {
            // Check variable flags
            if (AstVarScope* const vscp = VN_CAST(nodep, VarScope)) {
                const AstVar* const varp = vscp->varp();
                // Force has already been processed
                const bool hasExtRd =  //
                    varp->isPrimaryIO()  // Top level port - readable
                    || varp->isSigUserRdPublic()  // Readable by user
                    || varp->constPoolEntry()  // Held in V3ConstPool lookup cache, keep
                    ;
                const bool hasExtWr =  //
                    (varp->isPrimaryIO() && varp->isNonOutput())  // Top level port - writable
                    || varp->isSigUserRWPublic()  // Writable by user
                    || varp->keepPort()  // Kept port of a non-inlined module
                    ;
                if (hasExtRd) DfgVertexVar::setHasExtRdRefs(vscp);
                if (hasExtWr) DfgVertexVar::setHasExtWrRefs(vscp);
                if (VN_IS(vscp->scopep()->modp(), Iface)) ifaceVscps.push_back(vscp);
                return;
            }
            // Check member references. The referenced instance is not known statically.
            if (const AstMemberRef* const refp = VN_CAST(nodep, MemberRef)) {
                AstVar* const varp = refp->varp();
                if (refp->access().isReadOrRW()) varp->user1(varp->user1() | 0x01);
                if (refp->access().isWriteOrRW()) varp->user1(varp->user1() | 0x02);
                return;
            }
            // Variables read by descriptors are read externally
            if (const AstRtmdVar* const sigp = VN_CAST(nodep, RtmdVar)) {
                if (sigp->refp()) DfgVertexVar::setHasExtRdRefs(sigp->vscp());
                return;
            }
            // Check references
            if (const AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
                if (refp->access().isRW()) DfgVertexVar::setHasRWRefs(refp->varScopep());
                UASSERT_OBJ(!refp->classOrPackagep(), refp, "V3Scope should have removed");
                return;
            }
            UASSERT_OBJ(!VN_IS(nodep, VarXRef), nodep, "V3Scope should have removed");
            // Check cell ports
            if (const AstCell* const cellp = VN_CAST(nodep, Cell)) {
                // Why does this not hold?
                UASSERT_OBJ(true || !cellp->pinsp(), cellp, "Pins should have been lowered");
                return;
            }
        });
        // Mark all instances of variables read through a member reference.
        // Written vars are rejected by V3Dfg::isSupported.
        for (AstVarScope* const vscp : ifaceVscps) {
            if (vscp->varp()->user1() & 0x01) DfgVertexVar::setHasExtRdRefs(vscp);
        }
    }

    void optimize(DfgGraph& dfg) {
        // Remove unobservable variabels and logic that drives only such variables
        V3DfgPasses::removeUnobservable(dfg, m_ctx);
        endOfStage("removeUnobservable", dfg, {});

        // Synthesize DfgLogic vertices
        V3DfgPasses::synthesize(dfg, m_ctx);
        endOfStage("synthesize", dfg, {});

        // Extract the cyclic sub-graphs, so breakCycles can operate on small graphs,
        // make all of them acyclic, then merge them back to the main graph
        {
            std::vector<std::unique_ptr<DfgGraph>> comps = dfg.extractCyclicComponents("cyclic");
            for (const auto& cp : comps) V3DfgPasses::breakCycles(*cp, m_ctx);
            dfg.mergeGraphs(std::move(comps));
            endOfStage("breakCycles", dfg, {});
        }

        // Split the now entirely acyclic DFG into [weakly] connected components
        std::vector<std::unique_ptr<DfgGraph>> comps = dfg.splitIntoComponents("acyclic");
        UASSERT(dfg.size() == 0, "DfgGraph should have become empty");
        endOfStage("splitAcyclic", dfg, comps);

        // Main pass pipeline - optimize each acyclic component
        {
            for (auto& cp : comps) V3DfgPasses::removeSelects(*cp, m_ctx.m_removeSelectsContext);
            endOfStage("removeSelects", dfg, comps);
            for (const auto& cp : comps) V3DfgPasses::inlineVars(*cp);
            endOfStage("inlineVars", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::cse(*cp, m_ctx.m_cseContext0);
            endOfStage("cse0", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::binToOneHot(*cp, m_ctx.m_binToOneHotContext);
            endOfStage("binToOneHot", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::peephole(*cp, m_ctx.m_peepholeContext);
            endOfStage("peephole", dfg, comps);

            // Accumulate patterns for reporting
            if (v3Global.opt.dumpDfgPatterns()) V3DfgPasses::dumpPatterns(comps);

            for (auto& cp : comps) V3DfgPasses::pushDownSels(*cp, m_ctx.m_pushDownSelsContext);
            endOfStage("pushDownSels", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::cse(*cp, m_ctx.m_cseContext1);
            endOfStage("cse1", dfg, comps);
        }

        // Merge everything back under the main graph
        dfg.mergeGraphs(std::move(comps));
        endOfStage("optimized", dfg, {});

        // Regularize the graph after merging it all back together so all
        // references are known and we only need to iterate the Ast once
        // to replace redundant variables.
        V3DfgPasses::regularize(dfg, m_ctx.m_regularizeContext);
        endOfStage("regularize", dfg, {});
    }

    explicit DataflowOptimize(AstNetlist* netlistp) {
        // Mark variables with external references
        markExternallyReferencedVariables(netlistp);
        // Dump stage stats
        endOfStage("init");
        // Post V3Scope application. Run on whole netlist.
        UINFO(4, "Applying DFG optimization to entire netlist");
        // Build the DFG of the entire netlist
        const std::unique_ptr<DfgGraph> dfgp = V3DfgPasses::astToDfg(*netlistp, m_ctx);
        endOfStage("astToDfg", *dfgp, {});
        // Actually process the graph
        optimize(*dfgp);
        // Mark FF-boundary activity cones before converting back to Ast
        if (v3Global.opt.optActivityCone() && !v3Global.opt.mtasks()) {
            VscpSet triggerVars;
            TriggerVarVisitor{netlistp, triggerVars};
            DfgConeMarker{*dfgp, triggerVars}.apply();
        }
        // Convert back to Ast
        V3DfgPasses::dfgToAst(*dfgp, m_ctx);
        if (v3Global.opt.optActivityCone()) {
            VscpSet clockedReads;
            ClockedReadVisitor{netlistp, clockedReads};
            const ClearUnsafeRegionsVisitor clear{netlistp, clockedReads};
            V3Stats::addStat("ActivityCone, Unsafe regions cleared", clear.cleared());
        }
        endOfStage("dfgToAst", *dfgp, {});
        // Reset interned types so the corresponding Ast types can be garbage collected
        DfgDataType::reset();
        // Dump stage stats
        endOfStage("fini");
    }

public:
    static void apply(AstNetlist* netlistp) { DataflowOptimize{netlistp}; }
};

void V3DfgOptimizer::optimize(AstNetlist* netlistp) {
    UINFO(2, __FUNCTION__ << ":");
    DataflowOptimize::apply(netlistp);
    V3Global::dumpCheckGlobalTree("dfg-optimize", 0, dumpTreeEitherLevel() >= 3);
}
