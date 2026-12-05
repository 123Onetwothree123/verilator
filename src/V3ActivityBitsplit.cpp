// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Bit-level splitting statistics for activity gating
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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3ActivityBitsplit.h"

#include "V3Stats.h"

#include <algorithm>
#include <unordered_map>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

class Mask final {
    int m_width = 0;
    std::vector<uint64_t> m_words;

    static size_t wordCount(int width) { return static_cast<size_t>(width + 63) / 64; }
    void clearUnused() {
        const int used = m_width % 64;
        if (used && !m_words.empty()) m_words.back() &= (1ULL << used) - 1;
    }

public:
    Mask() = default;
    explicit Mask(int width)
        : m_width{width}
        , m_words(wordCount(width), 0) {}
    static Mask all(int width) {
        Mask mask{width};
        std::fill(mask.m_words.begin(), mask.m_words.end(), ~0ULL);
        mask.clearUnused();
        return mask;
    }
    static Mask none(int width) { return Mask{width}; }

    int width() const { return m_width; }
    void set(int bit) {
        if (bit >= 0 && bit < m_width) m_words[bit / 64] |= 1ULL << (bit % 64);
    }
    bool get(int bit) const {
        return bit >= 0 && bit < m_width && ((m_words[bit / 64] >> (bit % 64)) & 1ULL);
    }
    uint64_t count() const {
        uint64_t bits = 0;
        for (int bit = 0; bit < m_width; ++bit) {
            if (get(bit)) ++bits;
        }
        return bits;
    }
    Mask slice(int lo, int width) const {
        Mask out{width};
        for (int bit = 0; bit < width; ++bit) {
            if (get(lo + bit)) out.set(bit);
        }
        return out;
    }
    Mask shift(int shift, int width) const {
        Mask out{width};
        for (int bit = 0; bit < m_width; ++bit) {
            if (get(bit)) out.set(bit + shift);
        }
        return out;
    }
    void orWith(const Mask& other) {
        const int words
            = std::min(static_cast<int>(m_words.size()), static_cast<int>(other.m_words.size()));
        for (int i = 0; i < words; ++i) m_words[i] |= other.m_words[i];
        clearUnused();
    }
};

struct VarInfo final {
    int width = 0;
    bool fourstate = false;
    bool isIO = false;
    bool isInput = false;
    bool isPublic = false;
    uint64_t reads = 0;
    uint64_t narrowReads = 0;
    uint64_t narrowReadUsedBits = 0;
    uint64_t writes = 0;
    uint64_t narrowWrites = 0;
    uint64_t clockedReads = 0;
    uint64_t clockedWrites = 0;
    uint64_t combReads = 0;
    uint64_t combWrites = 0;
    uint64_t initialWrites = 0;
    Mask readUnion;
    uint64_t driverConcat = 0;
    uint64_t driverReplicate = 0;
    uint64_t driverSel = 0;
    uint64_t driverVarRef = 0;
    uint64_t driverConst = 0;
    uint64_t driverOther = 0;

    explicit VarInfo(int width_)
        : width{width_}
        , readUnion{Mask::none(width_)} {}
};

uint64_t countSegments(const Mask& mask) {
    uint64_t segments = 0;
    bool inSegment = false;
    for (int bit = 0; bit < mask.width(); ++bit) {
        const bool used = mask.get(bit);
        if (used && !inSegment) ++segments;
        inSegment = used;
    }
    return segments;
}

class BitsplitStatsVisitor final : public VNVisitorConst {
    std::unordered_map<const AstVarScope*, VarInfo> m_vars;
    bool m_clocked = false;
    bool m_comb = false;
    bool m_initial = false;
    const AstNodeExpr* m_rhsRootp = nullptr;

    static bool isWideBasic(const AstVarScope* vscp, int& width, bool& fourstate) {
        const AstBasicDType* const dtypep = VN_CAST(vscp->dtypep()->skipRefp(), BasicDType);
        if (!dtypep || !dtypep->isIntegralOrPacked()) return false;
        width = dtypep->width();
        fourstate = dtypep->isFourstate();
        return width >= 32;
    }

    void record(AstVarRef* refp, const Mask& mask) {
        AstVarScope* const vscp = refp->varScopep();
        if (!vscp) return;
        int width = 0;
        bool fourstate = false;
        if (!isWideBasic(vscp, width, fourstate)) return;
        VarInfo& info = m_vars.try_emplace(vscp, width).first->second;
        info.fourstate = fourstate;
        const AstVar* const varp = vscp->varp();
        info.isIO = varp->isIO();
        info.isInput = varp->isInput();
        info.isPublic = varp->isSigPublic() || varp->isSigModPublic() || varp->isSigUserRdPublic()
                        || varp->isSigUserRWPublic();
        const bool narrow = mask.count() < static_cast<uint64_t>(width);
        if (refp->access().isReadOrRW()) {
            ++info.reads;
            if (narrow) {
                ++info.narrowReads;
                info.narrowReadUsedBits += mask.count();
            }
            if (m_clocked) ++info.clockedReads;
            if (m_comb) ++info.combReads;
            info.readUnion.orWith(mask);
        }
        if (refp->access().isWriteOrRW()) {
            ++info.writes;
            if (narrow) ++info.narrowWrites;
            if (m_clocked) ++info.clockedWrites;
            if (m_comb) ++info.combWrites;
            if (m_initial) ++info.initialWrites;
            if (m_rhsRootp) {
                if (VN_IS(m_rhsRootp, Concat)) {
                    ++info.driverConcat;
                } else if (VN_IS(m_rhsRootp, Replicate)) {
                    ++info.driverReplicate;
                } else if (VN_IS(m_rhsRootp, Sel)) {
                    ++info.driverSel;
                } else if (VN_IS(m_rhsRootp, VarRef)) {
                    ++info.driverVarRef;
                } else if (VN_IS(m_rhsRootp, Const)) {
                    ++info.driverConst;
                } else {
                    ++info.driverOther;
                }
            }
        }
    }

    void propagate(AstNodeExpr* nodep, const Mask& mask) {
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            record(refp, mask);
            return;
        }
        if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            propagate(selp->lsbp(), Mask::all(selp->lsbp()->width()));
            Mask fromMask = Mask::all(selp->fromp()->width());
            if (const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const)) {
                fromMask = mask.shift(lsbp->toUInt(), selp->fromp()->width());
            }
            propagate(selp->fromp(), fromMask);
            return;
        }
        if (AstConcat* const catp = VN_CAST(nodep, Concat)) {
            const int rhsWidth = catp->rhsp()->width();
            propagate(catp->lhsp(), mask.slice(rhsWidth, catp->lhsp()->width()));
            propagate(catp->rhsp(), mask.slice(0, rhsWidth));
            return;
        }
        if (AstReplicate* const repp = VN_CAST(nodep, Replicate)) {
            const int srcWidth = repp->srcp()->width();
            Mask srcMask = Mask::none(srcWidth);
            if (const AstConst* const countp = VN_CAST(repp->countp(), Const)) {
                const int count = static_cast<int>(countp->toUInt());
                for (int i = 0; i < count; ++i) srcMask.orWith(mask.slice(i * srcWidth, srcWidth));
            } else {
                srcMask = Mask::all(srcWidth);
            }
            propagate(repp->srcp(), srcMask);
            propagate(repp->countp(), Mask::all(repp->countp()->width()));
            return;
        }
        for (AstNode* childp = nodep->op1p(); childp; childp = childp->nextp()) {
            if (AstNodeExpr* const exprp = VN_CAST(childp, NodeExpr)) {
                propagate(exprp, Mask::all(exprp->width()));
            }
        }
    }

    void assign(AstNodeAssign* nodep) {
        VL_RESTORER(m_rhsRootp);
        m_rhsRootp = nodep->rhsp();
        propagate(nodep->lhsp(), Mask::all(nodep->lhsp()->width()));
        propagate(nodep->rhsp(), Mask::all(nodep->rhsp()->width()));
    }

    void visit(AstActive* nodep) override {
        VL_RESTORER(m_clocked);
        VL_RESTORER(m_comb);
        VL_RESTORER(m_initial);
        m_clocked = nodep->sentreep()->hasClocked();
        m_comb = nodep->sentreep()->hasCombo() || nodep->sentreep()->hasHybrid();
        m_initial = nodep->sentreep()->hasInitial();
        iterateChildrenConst(nodep);
    }
    void visit(AstSenTree* nodep) override {}
    void visit(AstInitial* nodep) override {
        VL_RESTORER(m_initial);
        m_initial = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStatic* nodep) override {
        VL_RESTORER(m_initial);
        m_initial = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstFinal* nodep) override {
        VL_RESTORER(m_initial);
        m_initial = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstAssignW* nodep) override {
        VL_RESTORER(m_comb);
        m_comb = true;
        assign(nodep);
    }
    void visit(AstNodeAssign* nodep) override { assign(nodep); }
    void visit(AstNodeExpr* nodep) override { propagate(nodep, Mask::all(nodep->width())); }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    explicit BitsplitStatsVisitor(AstNetlist* nodep) { iterateConst(nodep); }

    void report() const {
        uint64_t vars32 = 0;
        uint64_t vars64 = 0;
        uint64_t vars128 = 0;
        uint64_t vars2state32 = 0;
        uint64_t varBits32 = 0;
        uint64_t readRefs = 0;
        uint64_t narrowReadRefs = 0;
        uint64_t varsNarrow = 0;
        uint64_t varsNarrow2state = 0;
        uint64_t narrowUsedBits = 0;
        uint64_t narrowSourceBits = 0;
        uint64_t unionBits = 0;
        uint64_t deadBits = 0;
        uint64_t varsDead = 0;
        uint64_t varsSeg2 = 0;
        uint64_t varsSeg3 = 0;
        uint64_t varsSeg4 = 0;
        uint64_t varsSegMore = 0;
        uint64_t varsClockedRead = 0;
        uint64_t varsClockedWrite = 0;
        uint64_t varsCombWrite = 0;
        uint64_t varsPrimaryInput = 0;
        uint64_t varsPublic = 0;
        uint64_t varsFourstate = 0;
        uint64_t varsDriverConcat = 0;
        uint64_t varsDriverReplicate = 0;
        uint64_t varsDriverSel = 0;
        uint64_t varsDriverVarRef = 0;
        uint64_t varsDriverConst = 0;
        uint64_t varsDriverOther = 0;
        uint64_t varsEligible = 0;
        uint64_t eligibleBits = 0;
        uint64_t eligibleNarrowRefs = 0;
        uint64_t eligibleDeadBits = 0;
        uint64_t eligibleSeg2 = 0;
        uint64_t eligibleSeg3 = 0;
        uint64_t eligibleSeg4 = 0;
        for (const auto& pair : m_vars) {
            const VarInfo& info = pair.second;
            ++vars32;
            varBits32 += static_cast<uint64_t>(info.width);
            if (info.width >= 64) ++vars64;
            if (info.width >= 128) ++vars128;
            if (!info.fourstate) ++vars2state32;
            if (info.fourstate) ++varsFourstate;
            readRefs += info.reads;
            narrowReadRefs += info.narrowReads;
            if (info.narrowReads) {
                ++varsNarrow;
                if (!info.fourstate) ++varsNarrow2state;
            }
            narrowUsedBits += info.narrowReadUsedBits;
            narrowSourceBits += static_cast<uint64_t>(info.width) * info.narrowReads;
            const uint64_t used = info.readUnion.count();
            unionBits += used;
            deadBits += static_cast<uint64_t>(info.width) - used;
            if (used < static_cast<uint64_t>(info.width)) ++varsDead;
            const uint64_t segments = countSegments(info.readUnion);
            if (segments == 2) {
                ++varsSeg2;
            } else if (segments == 3) {
                ++varsSeg3;
            } else if (segments == 4) {
                ++varsSeg4;
            } else if (segments > 4) {
                ++varsSegMore;
            }
            if (info.clockedReads) ++varsClockedRead;
            if (info.clockedWrites) ++varsClockedWrite;
            if (info.combWrites) ++varsCombWrite;
            if (info.isInput && !info.writes) ++varsPrimaryInput;
            if (info.isPublic || info.isIO) ++varsPublic;
            if (info.driverConcat) ++varsDriverConcat;
            if (info.driverReplicate) ++varsDriverReplicate;
            if (info.driverSel) ++varsDriverSel;
            if (info.driverVarRef) ++varsDriverVarRef;
            if (info.driverConst) ++varsDriverConst;
            if (info.driverOther) ++varsDriverOther;
            const uint64_t splittableWrites = info.driverConcat + info.driverReplicate
                                              + info.driverSel + info.driverVarRef
                                              + info.driverConst;
            const bool eligible = !info.fourstate && !info.isIO && !info.isPublic
                                  && info.writes == 1 && !info.initialWrites && info.narrowReads
                                  && splittableWrites == info.writes
                                  && (segments >= 2 || used < static_cast<uint64_t>(info.width));
            if (eligible) {
                ++varsEligible;
                eligibleBits += static_cast<uint64_t>(info.width);
                eligibleNarrowRefs += info.narrowReads;
                eligibleDeadBits += static_cast<uint64_t>(info.width) - used;
                if (segments == 2) {
                    ++eligibleSeg2;
                } else if (segments == 3) {
                    ++eligibleSeg3;
                } else if (segments == 4) {
                    ++eligibleSeg4;
                }
            }
        }

        V3Stats::addStat("Bitsplit, Wide vars >=32 bits", vars32);
        V3Stats::addStat("Bitsplit, Wide vars >=64 bits", vars64);
        V3Stats::addStat("Bitsplit, Wide vars >=128 bits", vars128);
        V3Stats::addStat("Bitsplit, Wide vars 2-state >=32 bits", vars2state32);
        V3Stats::addStat("Bitsplit, Wide vars 4-state >=32 bits", varsFourstate);
        V3Stats::addStat("Bitsplit, Wide var bits", varBits32);
        V3Stats::addStat("Bitsplit, Wide read refs", readRefs);
        V3Stats::addStat("Bitsplit, Wide narrow read refs", narrowReadRefs);
        V3Stats::addStat("Bitsplit, Wide vars with narrow read", varsNarrow);
        V3Stats::addStat("Bitsplit, Wide vars with narrow read 2-state", varsNarrow2state);
        V3Stats::addStat("Bitsplit, Narrow read source bits", narrowSourceBits);
        V3Stats::addStat("Bitsplit, Narrow read used bits", narrowUsedBits);
        V3Stats::addStat("Bitsplit, Wide read union bits", unionBits);
        V3Stats::addStat("Bitsplit, Wide dead read bits", deadBits);
        V3Stats::addStat("Bitsplit, Wide vars with dead read bits", varsDead);
        V3Stats::addStat("Bitsplit, Wide vars with 2 read segments", varsSeg2);
        V3Stats::addStat("Bitsplit, Wide vars with 3 read segments", varsSeg3);
        V3Stats::addStat("Bitsplit, Wide vars with 4 read segments", varsSeg4);
        V3Stats::addStat("Bitsplit, Wide vars with >4 read segments", varsSegMore);
        V3Stats::addStat("Bitsplit, Wide vars clocked-read", varsClockedRead);
        V3Stats::addStat("Bitsplit, Wide vars clocked-written", varsClockedWrite);
        V3Stats::addStat("Bitsplit, Wide vars comb-written", varsCombWrite);
        V3Stats::addStat("Bitsplit, Wide vars primary input", varsPrimaryInput);
        V3Stats::addStat("Bitsplit, Wide vars public/IO", varsPublic);
        V3Stats::addStat("Bitsplit, Wide vars driven by concat", varsDriverConcat);
        V3Stats::addStat("Bitsplit, Wide vars driven by replicate", varsDriverReplicate);
        V3Stats::addStat("Bitsplit, Wide vars driven by sel", varsDriverSel);
        V3Stats::addStat("Bitsplit, Wide vars driven by varref", varsDriverVarRef);
        V3Stats::addStat("Bitsplit, Wide vars driven by const", varsDriverConst);
        V3Stats::addStat("Bitsplit, Wide vars driven by other", varsDriverOther);
        V3Stats::addStat("Bitsplit, Splittable vars", varsEligible);
        V3Stats::addStat("Bitsplit, Splittable var bits", eligibleBits);
        V3Stats::addStat("Bitsplit, Splittable narrow read refs", eligibleNarrowRefs);
        V3Stats::addStat("Bitsplit, Splittable dead read bits", eligibleDeadBits);
        V3Stats::addStat("Bitsplit, Splittable vars with 2 read segments", eligibleSeg2);
        V3Stats::addStat("Bitsplit, Splittable vars with 3 read segments", eligibleSeg3);
        V3Stats::addStat("Bitsplit, Splittable vars with 4 read segments", eligibleSeg4);
        if (vars32) {
            V3Stats::addStat("Bitsplit, Narrow-read var ratio (%)",
                             100.0 * static_cast<double>(varsNarrow) / vars32, 2);
            V3Stats::addStat("Bitsplit, Dead-bit ratio (%)",
                             100.0 * static_cast<double>(deadBits) / varBits32, 2);
        }
        if (readRefs) {
            V3Stats::addStat("Bitsplit, Narrow-read ref ratio (%)",
                             100.0 * static_cast<double>(narrowReadRefs) / readRefs, 2);
        }
    }
};

}  // namespace

void V3ActivityBitsplit::statsAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ": " << endl);
    const BitsplitStatsVisitor visitor{nodep};
    visitor.report();
}
