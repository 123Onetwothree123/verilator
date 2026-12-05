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
#include <functional>
#include <limits>
#include <map>
#include <queue>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VscpSet = std::unordered_set<AstVarScope*>;

//######################################################################
// FF-boundary activity regions
//
// A region is a connected set of driven DFG variables, partitioned into
// supernodes of a bounded operation count. Leaves are variables with no driver
// in the DFG (register state / primary inputs) or DfgPrev vertices. Each
// supernode is emitted as one AstAlways per AstScope, so it becomes one
// V3Order logic vertex / one V3Activity input-gated group.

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

    static uint64_t s_regions;  // Marked supernodes
    static uint64_t s_cones;  // Marked cones
    static uint64_t s_vars;  // Marked driven variables
    static uint64_t s_ops;  // Marked operation vertices
    static uint64_t s_inputs;  // Input variables compared by marked supernodes
    static uint64_t s_maxOps;  // Largest marked supernode in operation vertices
    static uint64_t s_opsBuckets[4];  // Supernode counts by operation count
    static uint64_t s_largeCones;  // Cones skipped for exceeding the variable limit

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

    void markGroup(const std::vector<DfgVertexVar*>& vars, int cone, uint32_t group) {
        std::unordered_set<const DfgVertexVar*> members;
        for (const DfgVertexVar* const varp : vars) members.emplace(varp);
        std::unordered_map<const DfgVertexVar*, uint32_t> ranks;
        const auto rankOf = [&](const DfgVertexVar* varp, auto&& self) -> uint32_t {
            const auto it = ranks.find(varp);
            if (it != ranks.end()) return it->second;
            uint32_t rank = 0;
            const auto depIt = m_directDeps.find(const_cast<DfgVertexVar*>(varp));
            if (depIt != m_directDeps.end()) {
                for (const DfgVertexVar* const dep : depIt->second) {
                    if (!members.count(dep)) continue;
                    rank = std::max(rank, self(dep, self) + 1);
                }
            }
            ranks.emplace(varp, rank);
            return rank;
        };
        for (const DfgVertexVar* const varp : vars) rankOf(varp, rankOf);
        for (DfgVertexVar* const varp : vars) {
            varp->activityRegion(cone);
            varp->activityCone(cone);
            varp->activityGroup(group);
            varp->activityRank(ranks.at(varp));
        }
        ++s_regions;
        s_vars += vars.size();
        for (const DfgVertexVar* const varp : vars) {
            if (varp->srcp()) s_ops += depsOf(varp->srcp()).m_ops;
        }
    }

    std::vector<std::vector<DfgVertexVar*>>
    partition(const std::vector<DfgVertexVar*>& vars, uint64_t maxOps, uint64_t minOps) {
        const size_t n = vars.size();
        std::unordered_map<const DfgVertexVar*, size_t> localIndex;
        for (size_t i = 0; i < n; ++i) localIndex.emplace(vars[i], i);

        std::vector<std::vector<size_t>> deps(n);
        std::vector<std::vector<AstVarScope*>> leaves(n);
        std::vector<uint64_t> weight(n);
        for (size_t i = 0; i < n; ++i) {
            const DepInfo& info = depsOf(vars[i]->srcp());
            weight[i] = std::max<uint64_t>(1, info.m_ops);
            std::unordered_set<AstVarScope*> leafSet;
            for (AstVarScope* const leaf : info.m_leaves) leafSet.emplace(leaf);
            leaves[i].assign(leafSet.begin(), leafSet.end());
            std::unordered_set<size_t> depSet;
            const auto it = m_directDeps.find(vars[i]);
            if (it != m_directDeps.end()) {
                for (DfgVertexVar* const dep : it->second) {
                    const auto lit = localIndex.find(dep);
                    if (lit != localIndex.end()) depSet.emplace(lit->second);
                }
            }
            deps[i].assign(depSet.begin(), depSet.end());
            std::sort(deps[i].begin(), deps[i].end());
        }

        std::vector<size_t> topo;
        {
            std::vector<size_t> indegree(n, 0);
            std::vector<std::vector<size_t>> consumers(n);
            for (size_t i = 0; i < n; ++i) {
                for (const size_t dep : deps[i]) {
                    consumers[dep].emplace_back(i);
                    ++indegree[i];
                }
            }
            std::priority_queue<size_t, std::vector<size_t>, std::greater<size_t>> ready;
            for (size_t i = 0; i < n; ++i) {
                if (indegree[i] == 0) ready.emplace(i);
            }
            while (!ready.empty()) {
                const size_t index = ready.top();
                ready.pop();
                topo.emplace_back(index);
                for (const size_t next : consumers[index]) {
                    if (--indegree[next] == 0) ready.emplace(next);
                }
            }
            if (topo.size() != n) return {};
        }

        std::vector<size_t> parent(n);
        std::vector<uint64_t> cost(n);
        for (size_t i = 0; i < n; ++i) {
            parent[i] = i;
            cost[i] = weight[i];
        }
        const auto findRoot = [&parent](size_t index) {
            while (parent[index] != index) {
                parent[index] = parent[parent[index]];
                index = parent[index];
            }
            return index;
        };
        const auto unite = [&](size_t ap, size_t bp) {
            ap = findRoot(ap);
            bp = findRoot(bp);
            if (ap == bp) return;
            parent[bp] = ap;
            cost[ap] += cost[bp];
        };
        std::unordered_map<size_t, std::unordered_set<size_t>> successors;
        std::unordered_map<size_t, std::unordered_set<size_t>> predecessors;
        const auto rebuildGraph = [&]() {
            successors.clear();
            predecessors.clear();
            for (size_t i = 0; i < n; ++i) {
                const size_t source = findRoot(i);
                for (const size_t dep : deps[i]) {
                    const size_t destination = findRoot(dep);
                    if (source == destination) continue;
                    successors[source].emplace(destination);
                    predecessors[destination].emplace(source);
                }
            }
        };
        rebuildGraph();
        for (auto it = topo.rbegin(); it != topo.rend(); ++it) {
            const size_t group = findRoot(*it);
            const auto sit = successors.find(group);
            if (sit == successors.end() || sit->second.size() != 1) continue;
            const size_t next = findRoot(*sit->second.begin());
            if (next == group || cost[group] + cost[next] > maxOps) continue;
            unite(group, next);
        }
        rebuildGraph();
        for (const size_t index : topo) {
            const size_t group = findRoot(index);
            if (group != index) continue;
            const auto pit = predecessors.find(group);
            if (pit == predecessors.end() || pit->second.size() != 1) continue;
            const size_t previous = findRoot(*pit->second.begin());
            if (previous == group || cost[group] + cost[previous] > maxOps) continue;
            unite(previous, group);
        }
        rebuildGraph();
        {
            std::map<std::vector<size_t>, size_t> firstByPredecessors;
            for (const size_t index : topo) {
                const size_t group = findRoot(index);
                if (group != index) continue;
                const auto pit = predecessors.find(group);
                if (pit == predecessors.end() || pit->second.empty()) continue;
                std::vector<size_t> key;
                for (const size_t previous : pit->second) key.emplace_back(findRoot(previous));
                std::sort(key.begin(), key.end());
                key.erase(std::unique(key.begin(), key.end()), key.end());
                const auto fit = firstByPredecessors.find(key);
                if (fit == firstByPredecessors.end()) {
                    firstByPredecessors.emplace(key, group);
                    continue;
                }
                const size_t first = findRoot(fit->second);
                if (first == group || cost[first] + cost[group] > maxOps) continue;
                unite(first, group);
            }
        }
        rebuildGraph();

        std::unordered_map<size_t, size_t> nodeIndex;
        std::vector<size_t> nodes;
        for (const size_t index : topo) {
            const size_t root = findRoot(index);
            if (nodeIndex.emplace(root, nodes.size()).second) nodes.emplace_back(root);
        }
        const size_t numNodes = nodes.size();
        std::vector<std::vector<size_t>> nodeMembers(numNodes);
        for (size_t i = 0; i < n; ++i) {
            nodeMembers[nodeIndex.at(findRoot(i))].emplace_back(i);
        }
        std::vector<std::vector<size_t>> nodePredecessors(numNodes);
        std::vector<std::vector<AstVarScope*>> nodeLeaves(numNodes);
        for (size_t k = 0; k < numNodes; ++k) {
            std::unordered_set<size_t> predSet;
            std::unordered_set<AstVarScope*> leafSet;
            for (const size_t member : nodeMembers[k]) {
                leafSet.insert(leaves[member].begin(), leaves[member].end());
                for (const size_t dep : deps[member]) {
                    const size_t destination = nodeIndex.at(findRoot(dep));
                    if (destination != k) predSet.emplace(destination);
                }
            }
            nodePredecessors[k].assign(predSet.begin(), predSet.end());
            std::sort(nodePredecessors[k].begin(), nodePredecessors[k].end());
            nodeLeaves[k].assign(leafSet.begin(), leafSet.end());
        }

        std::vector<std::vector<size_t>> nodeSuccessors(numNodes);
        std::vector<size_t> indegree(numNodes, 0);
        for (size_t k = 0; k < numNodes; ++k) {
            for (const size_t previous : nodePredecessors[k]) {
                nodeSuccessors[previous].emplace_back(k);
                ++indegree[k];
            }
        }
        std::vector<size_t> nodeOrder;
        {
            std::priority_queue<size_t, std::vector<size_t>, std::greater<size_t>> ready;
            for (size_t k = 0; k < numNodes; ++k) {
                if (indegree[k] == 0) ready.emplace(k);
            }
            while (!ready.empty()) {
                const size_t k = ready.top();
                ready.pop();
                nodeOrder.emplace_back(k);
                for (const size_t next : nodeSuccessors[k]) {
                    if (--indegree[next] == 0) ready.emplace(next);
                }
            }
            if (nodeOrder.size() != numNodes) return {};
        }
        std::vector<size_t> position(numNodes);
        for (size_t k = 0; k < numNodes; ++k) position[nodeOrder[k]] = k;

        std::vector<uint64_t> ops(numNodes);
        std::vector<std::vector<size_t>> preds(numNodes);
        std::vector<std::vector<AstVarScope*>> nodeInputs(numNodes);
        for (size_t k = 0; k < numNodes; ++k) {
            const size_t index = nodeOrder[k];
            ops[k] = cost[nodes[index]];
            nodeInputs[k] = nodeLeaves[index];
            for (const size_t previous : nodePredecessors[index]) {
                preds[k].emplace_back(position[previous]);
            }
            std::sort(preds[k].begin(), preds[k].end());
        }

        const uint64_t inf = std::numeric_limits<uint64_t>::max();
        std::vector<uint64_t> best(numNodes + 1, inf);
        std::vector<size_t> back(numNodes + 1, numNodes);
        best[0] = 0;
        for (size_t i = 0; i < numNodes; ++i) {
            if (best[i] == inf) continue;
            std::unordered_set<size_t> external;
            std::unordered_set<AstVarScope*> inputs;
            uint64_t totalOps = 0;
            for (size_t j = i; j < numNodes; ++j) {
                totalOps += ops[j];
                if (totalOps > maxOps && j > i) break;
                for (const size_t previous : preds[j]) {
                    if (previous < i) external.emplace(previous);
                }
                inputs.insert(nodeInputs[j].begin(), nodeInputs[j].end());
                const uint64_t groupCost = external.size() + inputs.size();
                if (best[i] + groupCost < best[j + 1]) {
                    best[j + 1] = best[i] + groupCost;
                    back[j + 1] = i;
                }
            }
        }
        if (best[numNodes] == inf) return {};
        std::vector<std::pair<size_t, size_t>> ranges;
        for (size_t end = numNodes; end > 0;) {
            const size_t start = back[end];
            ranges.emplace_back(start, end);
            end = start;
        }
        std::reverse(ranges.begin(), ranges.end());

        std::vector<uint64_t> prefix(numNodes + 1, 0);
        for (size_t k = 0; k < numNodes; ++k) prefix[k + 1] = prefix[k] + ops[k];
        const auto rangeOps = [&prefix](const std::pair<size_t, size_t>& range) {
            return prefix[range.second] - prefix[range.first];
        };
        std::vector<std::pair<size_t, size_t>> groups;
        for (const auto& range : ranges) {
            if (!groups.empty()
                && (rangeOps(groups.back()) < minOps || rangeOps(range) < minOps)) {
                groups.back().second = range.second;
            } else {
                groups.emplace_back(range);
            }
        }

        std::vector<std::vector<DfgVertexVar*>> result;
        for (const auto& range : groups) {
            std::vector<DfgVertexVar*> group;
            std::unordered_set<size_t> external;
            std::unordered_set<AstVarScope*> inputs;
            for (size_t k = range.first; k < range.second; ++k) {
                for (const size_t member : nodeMembers[nodeOrder[k]]) {
                    group.emplace_back(vars[member]);
                }
                for (const size_t previous : preds[k]) {
                    if (previous < range.first) external.emplace(previous);
                }
                inputs.insert(nodeInputs[k].begin(), nodeInputs[k].end());
            }
            s_inputs += external.size() + inputs.size();
            s_maxOps = std::max(s_maxOps, rangeOps(range));
            const uint64_t opsInGroup = rangeOps(range);
            if (opsInGroup < 20) {
                ++s_opsBuckets[0];
            } else if (opsInGroup < 50) {
                ++s_opsBuckets[1];
            } else if (opsInGroup < 100) {
                ++s_opsBuckets[2];
            } else {
                ++s_opsBuckets[3];
            }
            result.emplace_back(std::move(group));
        }
        return result;
    }

    bool markComponent(const std::vector<DfgVertexVar*>& vars, int cone) {
        AstScope* const scopep = scopeOf(vars.front());
        std::unordered_set<AstVarScope*> written;
        for (const DfgVertexVar* const varp : vars) {
            if (m_triggerFanin.count(varp)) return false;
            if (varp->isVolatile()) return false;
            if (scopeOf(varp) != scopep) return false;
            if (m_triggerVars.count(varp->vscp())) return false;
            if (!written.emplace(varp->vscp()).second) return false;
        }
        std::unordered_set<AstVarScope*> leaves;
        for (DfgVertexVar* const varp : vars) {
            if (!varp->srcp()) continue;
            const DepInfo& info = depsOf(varp->srcp());
            if (info.m_hasPrev) return false;
            for (AstVarScope* const leaf : info.m_leaves) leaves.emplace(leaf);
        }
        for (AstVarScope* const leaf : leaves) {
            if (leaf->scopep() != scopep) return false;
        }

        const uint64_t maxOps
            = static_cast<uint64_t>(std::max(1, v3Global.opt.optActivitySupernodeMax()));
        const uint64_t minOps
            = static_cast<uint64_t>(std::max(1, v3Global.opt.optActivitySupernodeMin()));
        const std::vector<std::vector<DfgVertexVar*>> groups = partition(vars, maxOps, minOps);
        if (groups.empty()) return false;
        ++s_cones;
        for (size_t group = 0; group < groups.size(); ++group) {
            markGroup(groups[group], cone, static_cast<uint32_t>(group));
        }
        return true;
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
        int nextCone = 0;
        for (const auto& pair : components) {
            const std::vector<DfgVertexVar*>& vars = pair.second;
            if (vars.empty()) continue;
            if (vars.size() > maxVars) {
                ++s_largeCones;
                continue;
            }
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
            markComponent(vars, ++nextCone);
        }
        V3Stats::addStat("ActivityCone, Regions", s_regions);
        V3Stats::addStat("ActivityCone, Cones", s_cones);
        V3Stats::addStat("ActivityCone, Marked variables", s_vars);
        V3Stats::addStat("ActivityCone, Marked operations", s_ops);
        V3Stats::addStat("ActivityCone, Supernode inputs", s_inputs);
        V3Stats::addStat("ActivityCone, Largest supernode", s_maxOps);
        V3Stats::addStat("ActivityCone, Supernodes under 20 ops", s_opsBuckets[0]);
        V3Stats::addStat("ActivityCone, Supernodes 20-49 ops", s_opsBuckets[1]);
        V3Stats::addStat("ActivityCone, Supernodes 50-99 ops", s_opsBuckets[2]);
        V3Stats::addStat("ActivityCone, Supernodes 100+ ops", s_opsBuckets[3]);
        V3Stats::addStat("ActivityCone, Large cones skipped", s_largeCones);
    }
};

uint64_t DfgConeMarker::s_regions = 0;
uint64_t DfgConeMarker::s_cones = 0;
uint64_t DfgConeMarker::s_vars = 0;
uint64_t DfgConeMarker::s_ops = 0;
uint64_t DfgConeMarker::s_inputs = 0;
uint64_t DfgConeMarker::s_maxOps = 0;
uint64_t DfgConeMarker::s_opsBuckets[4] = {0, 0, 0, 0};
uint64_t DfgConeMarker::s_largeCones = 0;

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
// Collect values read by clocked/hybrid logic. Regions writing them are on a
// trigger/clock path and must not be gated.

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

//######################################################################
// Clear region marks that write values consumed by clocked/hybrid logic.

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
