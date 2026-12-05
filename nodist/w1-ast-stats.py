#!/usr/bin/env python3
import collections
import json
import re
import sys

WIDTH_BUCKETS = [(1, 1), (2, 7), (8, 15), (16, 31), (32, 63), (64, 127), (128, 255),
                 (256, 511), (512, 1023), (1024, 1 << 30)]


def bucket(width):
    for lo, hi in WIDTH_BUCKETS:
        if lo <= width <= hi:
            return f"{lo}-{hi}" if hi < (1 << 30) else f">={lo}"
    return "0"


class Ast:
    def __init__(self, data):
        self.data = data
        self.byAddr = {}
        self.widthMemo = {}
        self._index(data)

    def _index(self, node):
        if isinstance(node, dict):
            addr = node.get("addr")
            if addr is not None and addr not in self.byAddr:
                self.byAddr[addr] = node
            for value in node.values():
                self._index(value)
        elif isinstance(node, list):
            for value in node:
                self._index(value)

    @staticmethod
    def _rangeWidth(text):
        match = re.search(r"\[?(-?\d+):(-?\d+)\]?", text or "")
        if not match:
            return 0
        return abs(int(match.group(1)) - int(match.group(2))) + 1

    def width(self, node):
        if not node:
            return 0
        addr = node.get("addr")
        if addr in self.widthMemo:
            return self.widthMemo[addr]
        self.widthMemo[addr] = 0
        kind = node.get("type")
        width = 0
        if node.get("range"):
            width = self._rangeWidth(node["range"])
        elif kind == "BASICDTYPE":
            keyword = node.get("keyword", "")
            width = {
                "bit": 1,
                "logic": 1,
                "reg": 1,
                "wire": 1,
                "int": 32,
                "integer": 32,
                "longint": 64,
                "shortint": 16,
                "byte": 8,
                "time": 64,
                "real": 64,
                "realtime": 64,
                "QData": 64,
                "IData": 32,
                "string": 0,
            }.get(keyword, 0)
            if node.get("generic") and keyword in ("bit", "logic") and not node.get("range"):
                width = 1
        elif kind in ("PACKARRAYDTYPE", "UNPACKARRAYDTYPE"):
            elem = self.width(self.byAddr.get(node.get("refDTypep")))
            count = 1
            if kind == "PACKARRAYDTYPE":
                count = self._rangeWidth(node.get("declRange"))
            width = elem * count
        elif kind in ("REFDTYPE", "ENUMDTYPE", "MEMBERDTYPE", "ASSOCARRAYDTYPE"):
            width = self.width(self.byAddr.get(node.get("refDTypep")))
        elif kind == "STRUCTDTYPE":
            width = sum(self.width(member) for member in node.get("membersp", []))
        elif kind == "UNIONDTYPE":
            width = max((self.width(member) for member in node.get("membersp", [])), default=0)
        elif kind == "VOIDDTYPE":
            width = 0
        else:
            dtypep = node.get("dtypep")
            if dtypep and dtypep != node.get("addr"):
                width = self.width(self.byAddr.get(dtypep))
        self.widthMemo[addr] = width
        return width

    def walk(self, node, parent=None, visit=None):
        if isinstance(node, dict):
            if visit:
                visit(node, parent)
            for key, value in node.items():
                if key in ("dtypep", "varp", "refDTypep"):
                    continue
                self.walk(value, node, visit)
        elif isinstance(node, list):
            for value in node:
                self.walk(value, parent, visit)


def varName(ast, ref):
    var = ast.byAddr.get(ref.get("varp"))
    if var:
        return var.get("name") or var.get("verilogName") or ""
    return ref.get("name") or ""


def resetLike(name):
    return bool(re.search(r"(?i)(reset|rst)", name))


def main(path):
    with open(path) as handle:
        data = json.load(handle)
    ast = Ast(data)

    selTotal = 0
    selWideBase = 0
    selNarrowWide = 0
    selBitWide = 0
    selBaseBuckets = collections.Counter()
    selRatioBuckets = collections.Counter()
    selBaseWidths = collections.Counter()
    varRefs = collections.Counter()
    varRefsUnderSel = collections.Counter()
    varWidth = {}
    alwaysKinds = collections.Counter()
    combBlocks = []
    clockedBlocks = 0
    resetIfs = 0
    resetIfInClocked = 0
    allIfInClocked = 0
    assignsUnderResetIf = 0

    def countStmts(node):
        if isinstance(node, dict):
            return 1 + sum(countStmts(v) for k, v in node.items()
                           if k not in ("dtypep", "varp", "refDTypep"))
        if isinstance(node, list):
            return sum(countStmts(v) for v in node)
        return 0

    def subtreeHasReset(node):
        found = False

        def visit(n, _parent):
            nonlocal found
            if n.get("type") == "VARREF" and resetLike(varName(ast, n)):
                found = True
            if n.get("type") == "VARXREF" and resetLike(n.get("name", "")):
                found = True

        ast.walk(node, visit=visit)
        return found

    def visit(node, parent):
        nonlocal selTotal, selWideBase, selNarrowWide, selBitWide
        nonlocal clockedBlocks, resetIfs, resetIfInClocked, allIfInClocked
        nonlocal assignsUnderResetIf
        kind = node.get("type")
        if kind == "VARREF":
            name = varName(ast, node)
            varRefs[name] += 1
            width = ast.width(ast.byAddr.get(node.get("dtypep")))
            if width:
                varWidth[name] = max(varWidth.get(name, 0), width)
            if parent and parent.get("type") in ("SEL", "ARRAYSEL"):
                varRefsUnderSel[name] += 1
        elif kind == "SEL":
            selTotal += 1
            fromp = node.get("fromp") or []
            base = ast.width(ast.byAddr.get(fromp[0].get("dtypep"))) if fromp else 0
            used = node.get("widthConst") or ast.width(ast.byAddr.get(node.get("dtypep")))
            selBaseBuckets[bucket(base)] += 1
            selBaseWidths[base] += 1
            if used and base:
                selRatioBuckets[f"{'1' if used == 1 else ('<1/2' if used * 2 < base else ('<full' if used < base else 'full'))}"] += 1
            if base >= 32:
                selWideBase += 1
                if used < base:
                    selNarrowWide += 1
                if used == 1:
                    selBitWide += 1
        elif kind == "ALWAYS":
            keyword = node.get("keyword", "")
            alwaysKinds[keyword] += 1
            sentree = node.get("sentreep") or []
            clocked = any(item.get("edgeType") in ("POS", "NEG")
                          for tree in sentree for item in tree.get("sensesp", []))
            body = node.get("stmtsp") or []
            instrs = sum(countStmts(stmt) for stmt in body)
            if clocked:
                clockedBlocks += 1

                def visitBody(n, p):
                    nonlocal allIfInClocked, resetIfInClocked, assignsUnderResetIf
                    if n.get("type") == "IF":
                        allIfInClocked += 1
                        if subtreeHasReset(n.get("condp")):
                            resetIfInClocked += 1
                            assignsUnderResetIf += sum(
                                countStmts(x) for key in ("thensp", "elsesp")
                                for x in (n.get(key) or []))
                for stmt in body:
                    ast.walk(stmt, visit=visitBody)
            else:
                combBlocks.append((instrs, node.get("loc", "")))

    ast.walk(data, visit=visit)

    wideVars = {name: w for name, w in varWidth.items() if w >= 32}
    wideRefs = sum(varRefs[name] for name in wideVars)
    wideRefsSliced = sum(varRefsUnderSel[name] for name in wideVars)

    print(f"== {path}")
    print("SEL total:", selTotal)
    print("SEL base width >=32:", selWideBase,
          f"narrow(used<base): {selNarrowWide} ({100.0 * selNarrowWide / max(1, selWideBase):.1f}%)",
          f"bit(used==1): {selBitWide} ({100.0 * selBitWide / max(1, selWideBase):.1f}%)")
    print("SEL base width buckets:", dict(sorted(selBaseBuckets.items())))
    print("SEL used/base:", dict(selRatioBuckets))
    print("top SEL base widths:", selBaseWidths.most_common(12))
    print(f"wide vars (>=32b): {len(wideVars)}  refs: {wideRefs}  refs under SEL/ARRAYSEL: {wideRefsSliced}"
          f" ({100.0 * wideRefsSliced / max(1, wideRefs):.1f}%)")
    print("always kinds:", dict(alwaysKinds))
    print("clocked blocks:", clockedBlocks, "comb blocks:", len(combBlocks))
    combBlocks.sort(reverse=True)
    totalComb = sum(x[0] for x in combBlocks)
    print(f"comb statements: {totalComb}  top: {combBlocks[:10]}")
    quant = [0, 0, 0, 0]
    for instrs, _ in combBlocks:
        for i, limit in enumerate((1, 10, 100)):
            if instrs <= limit:
                quant[i] += 1
    print("comb block size <=1/<=10/<=100/>100:",
          sum(1 for x in combBlocks if x[0] <= 1),
          sum(1 for x in combBlocks if x[0] <= 10),
          sum(1 for x in combBlocks if x[0] <= 100),
          sum(1 for x in combBlocks if x[0] > 100))
    print("clocked IF:", allIfInClocked, "reset-like IF:", resetIfInClocked,
          f"({100.0 * resetIfInClocked / max(1, allIfInClocked):.1f}%)",
          "statements under reset IF:", assignsUnderResetIf)


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        main(arg)
