#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_strong4_gate.py -- Stage 2a: 강해결 게이트 샤드와 스모크 테스트 (Strong4Gate/) 를 만든다.

증명서는 strong4_data 를 통해 읽기만 한다.  전체 70,036 엔트리는 만들지 않는다.

    Strong4Gate/LeafData, LeafProof        게이트 1: rank 8 T6 단말 정규형의 실제 버킷 하나 (LEAF_N 개)
    Strong4Gate/LeafBigData, LeafBigProof  보조: 같은 자리의 2 * LEAF_N 개 (메모리가 샤드 크기에 따라 어떻게 느는지)
    Strong4Gate/LeafSpread*                보조: 열쇠 공간 전체에서 고르게 뽑은 LEAF_N 개 (T6 비용의 대표값)
    Strong4Gate/E6*                        보조: rank 6 엔트리의 실제 버킷 하나 (자식이 표에 있는 경우와 닫힘 검사의 비용)
    Strong4Gate/E7Data, E7L_nn, E7Table    게이트 2 의 자료: rank 7 엔트리의 실제 버킷 하나 (ENTRY_N 개) 와 그 자식 단말
    Strong4Gate/E7Proof                    게이트 2: 값 인증 + 도달 닫힘 (entryCheck)
    Strong4Gate/E7Agree                    게이트 2: 그 버킷에서 evalMask 가 표의 값과 일치 (agreeCheck)
    Strong4Gate/SmokeData, SmokeProof      스모크: rank 6 엔트리 하나를 뿌리로 하는 축소 증명서 -> 사양 수준의 승패 정리
    Strong4Gate/Audit                      #check / #print axioms
"""
import os, sys
sys.dont_write_bytecode = True
import strong4_data as sd

LEAF_N, ENTRY_N, OUT = 150, 250, "Strong4Gate"
HEAD = "gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다."

def tr(items, depth=0):
    """정렬된 (열쇠, 값) 목록 -> 균형 이진 탐색 나무 항."""
    if not items: return ".leaf"
    m = len(items) // 2
    k, v = items[m]
    l, r = tr(items[:m], depth + 1), tr(items[m + 1:], depth + 1)
    if depth < 5 and len(items) > 6:
        pad = "\n" + "  " * (depth + 2)
        return "(.node%s%s %d %d%s%s)" % (pad, l, k, v, pad, r)
    return "(.node %s %d %d %s)" % (l, k, v, r)

def dirterm(shards):
    """[(이름, 첫 열쇠)] -> 디렉터리 항."""
    if len(shards) == 1: return "(.shard %s)" % shards[0][0]
    m = len(shards) // 2
    return "(.split %s %d %s)" % (dirterm(shards[:m]), shards[m][1], dirterm(shards[m:]))

def allp(names):
    """디렉터리와 같은 모양의 증명 항."""
    if len(names) == 1: return names[0]
    m = len(names) // 2
    return "(And.intro %s %s)" % (allp(names[:m]), allp(names[m:]))

def write(mod, lines):
    open(os.path.join(OUT, mod + ".lean"), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")

def data_mod(mod, doc, name, items, imports=("NoGo4.StrongCert",)):
    write(mod, ["/-", "Strong4Gate.%s -- %s  %s" % (mod, doc, HEAD), "-/"] + ["import %s" % i for i in imports]
          + ["namespace Strong4Gate", "open NoGo4", "", "def %s : Tr :=" % name, "  " + tr(items), "", "end Strong4Gate"])

def proof_mod(mod, doc, imports, thms):
    L = ["/-", "Strong4Gate.%s -- %s  %s" % (mod, doc, HEAD), "-/"] + ["import %s" % i for i in imports]
    L += ["namespace Strong4Gate", "open NoGo4", ""]
    for name, stmt in thms: L += ["theorem %s : %s := by decide +kernel" % (name, stmt), ""]
    write(mod, L + ["end Strong4Gate"])

def allterm(items, names):
    """tr(items) 와 같은 모양으로 항목별 정리를 모으는 증명 항."""
    if not items: return "Tr.all_leaf"
    m = len(items) // 2
    return "(Tr.all_node %s %s %s)" % (names[m], allterm(items[:m], names[:m]), allterm(items[m + 1:], names[m + 1:]))

def leaf_thms(prefix, treename, items):
    """단말마다 정리 하나 + 나무 전체의 정리.  (샤드 전체를 한 번에 계산하면 메모리가 단말 수에 비례해 쌓인다.)"""
    names = ["%s%04d" % (prefix, i) for i in range(len(items))]
    L = ["theorem %s : leafCheck %d %d = true := by decide +kernel" % (n, k, x) for n, (k, x) in zip(names, items)]
    L += ["", "theorem %s_ok : %s.all leafCheck = true :=" % (treename, treename), "  " + allterm(items, names), ""]
    return L

def leaf_proof_mod(mod, doc, imports, prefix, treename, items):
    write(mod, ["/-", "Strong4Gate.%s -- %s  %s" % (mod, doc, HEAD), "-/"] + ["import %s" % i for i in imports]
          + ["namespace Strong4Gate", "open NoGo4", ""] + leaf_thms(prefix, treename, items) + ["end Strong4Gate"])

def children(d, r, k, v):
    """엔트리의 합법 자식: (q, 자식 열쇠, 종류) -- 종류 'E' 표, 'L' 단말, 'S' 닫힘에서만 보는 작은 판, 'X' 돌 8개."""
    b, w, blk = sd.unkey(k)
    out = []
    for q in range(16):
        if not sd.legal(b, w, blk, q): continue
        cb, cw = sd.put(b, w, blk, q)
        ck = sd.canon(cb, cw, not blk)[0]
        if r < 7 and ck in d.entries[r + 1]: out.append((q, ck, "E"))
        elif ck in d.leaves[r + 1]: out.append((q, ck, "L"))
        else: out.append((q, ck, "X" if r + 1 >= 8 else "S"))
    return out

def needed(v, q): return v == 0 or v == q + 1

def main():
    d = sd.Data()
    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        if f.endswith(".lean"): os.remove(os.path.join(OUT, f))
    E = "Dir.empty"
    info = {}

    # ---- 게이트 1: rank 8 단말 버킷 하나
    L8 = sorted(d.leaves[8].items())
    nb = -(-len(L8) // LEAF_N)
    i0 = (nb // 2) * LEAF_N
    g1, g1b = L8[i0:i0 + LEAF_N], L8[i0:i0 + 2 * LEAF_N]
    data_mod("LeafData", "게이트 1 의 자료: rank 8 T6 단말 정규형 %d개 (열쇠순 %d번째 버킷)." % (len(g1), nb // 2), "gLeaf", g1)
    leaf_proof_mod("LeafProof", "게이트 1: T6 단말 %d개의 평가 (단말마다 정리 하나)." % len(g1),
                   ["Strong4Gate.LeafData"], "gl", "gLeaf", g1)
    data_mod("LeafBigData", "보조 자료: rank 8 T6 단말 정규형 %d개." % len(g1b), "gLeafBig", g1b)
    leaf_proof_mod("LeafBigProof", "보조: T6 단말 %d개의 평가 (샤드 크기와 메모리)." % len(g1b),
                   ["Strong4Gate.LeafBigData"], "gb", "gLeafBig", g1b)
    step = len(L8) // LEAF_N
    g1s = L8[step // 2::step][:LEAF_N]
    data_mod("LeafSpreadData", "보조 자료: rank 8 T6 단말 정규형 %d개 (열쇠순으로 %d개마다 하나)." % (len(g1s), step), "gLeafSpread", g1s)
    leaf_proof_mod("LeafSpreadProof", "보조: 열쇠 공간 전체에서 고르게 뽑은 T6 단말 %d개의 평가." % len(g1s),
                   ["Strong4Gate.LeafSpreadData"], "gs", "gLeafSpread", g1s)
    info["leaf"] = (len(g1), sum(1 for _, x in g1 if x), len(g1b), len(g1s), sum(1 for _, x in g1s if x))

    # ---- 게이트 2: rank 7 엔트리 버킷 하나와 그 자식 단말
    E7 = sorted(d.entries[7].items())
    nb7 = -(-len(E7) // ENTRY_N)
    j0 = (nb7 // 2) * ENTRY_N
    g2 = E7[j0:j0 + ENTRY_N]
    leaves = {}
    nlegal = nneed = 0
    for k, v in g2:
        for q, ck, kind in children(d, 7, k, v):
            nlegal += 1
            if needed(v, q):
                assert kind == "L"; leaves[ck] = d.leaves[8][ck]; nneed += 1
    leaves = sorted(leaves.items())
    data_mod("E7Data", "게이트 2 의 자료: rank 7 엔트리 %d개 (열쇠순 %d번째 버킷)." % (len(g2), nb7 // 2), "gE7", g2)
    shards = []
    for i in range(0, len(leaves), LEAF_N):
        name = "gE7L_%02d" % (i // LEAF_N + 1)
        data_mod("E7L_%02d" % (i // LEAF_N + 1), "게이트 2 의 자료: 그 엔트리들의 자식인 rank 8 단말.", name, leaves[i:i + LEAF_N])
        shards.append((name, leaves[i][0]))
    write("E7Table", ["/-", "Strong4Gate.E7Table -- 게이트 2 의 조회 구조.  " + HEAD, "-/", "import Strong4Gate.E7Data"]
          + ["import Strong4Gate.E7L_%02d" % (i + 1) for i in range(len(shards))]
          + ["namespace Strong4Gate", "open NoGo4", "", "def gL8Dir : Dir :=", "  " + dirterm(shards), "",
             "/-- 엔트리 표: rank 7 에 이 버킷 하나. -/",
             "def gE : List Dir := [%s, .shard gE7]" % ", ".join([E] * 7),
             "/-- 단말 표: rank 8 에 위의 디렉터리. -/",
             "def gL : List Dir := [%s, gL8Dir]" % ", ".join([E] * 8), "", "end Strong4Gate"])
    proof_mod("E7Proof", "게이트 2: rank 7 엔트리 %d개의 값 인증과 도달 닫힘." % len(g2), ["Strong4Gate.E7Table"],
              [("gE7_ok", "gE7.all (entryCheck 7 (lookupL gE 8) (lookupL gL 8)) = true")])
    proof_mod("E7Agree", "게이트 2: 그 버킷에서 evalMask 가 표의 값과 일치.", ["Strong4Gate.E7Table"],
              [("gE7_agree", "gE7.all (agreeCheck (lookupL gE)) = true")])
    info["e7"] = (len(g2), sum(1 for _, v in g2 if v), nlegal, nneed, len(leaves), len(shards))

    # ---- 보조: rank 6 엔트리 버킷 하나 (자식이 표에 있는 경우와 닫힘 검사의 비용)
    E6 = sorted(d.entries[6].items())
    nb6 = -(-len(E6) // ENTRY_N)
    h0 = (nb6 // 2) * ENTRY_N
    g3 = E6[h0:h0 + ENTRY_N]
    c7, l7, kinds = {}, {}, {"E": 0, "L": 0, "S": 0}
    for k, v in g3:
        for q, ck, kind in children(d, 6, k, v):
            kinds[kind] += 1
            if kind == "E": c7[ck] = d.entries[7][ck]
            elif kind == "L": l7[ck] = d.leaves[7][ck]
    c7, l7 = sorted(c7.items()), sorted(l7.items())
    data_mod("E6Data", "보조 자료: rank 6 엔트리 %d개 (열쇠순 %d번째 버킷)." % (len(g3), nb6 // 2), "gE6", g3)
    cs = []
    for i in range(0, len(c7), ENTRY_N):
        name = "gE6C_%02d" % (i // ENTRY_N + 1)
        data_mod("E6C_%02d" % (i // ENTRY_N + 1), "보조 자료: 그 엔트리들의 자식인 rank 7 엔트리.", name, c7[i:i + ENTRY_N])
        cs.append((name, c7[i][0]))
    data_mod("E6L7", "보조 자료: 그 엔트리들의 자식인 rank 7 단말.", "gE6L7", l7)
    write("E6Table", ["/-", "Strong4Gate.E6Table -- 보조 게이트의 조회 구조.  " + HEAD, "-/", "import Strong4Gate.E6Data",
                      "import Strong4Gate.E6L7"] + ["import Strong4Gate.E6C_%02d" % (i + 1) for i in range(len(cs))]
          + ["namespace Strong4Gate", "open NoGo4", "", "def gC7Dir : Dir :=", "  " + dirterm(cs), "",
             "def gE6E : List Dir := [%s, .shard gE6, gC7Dir]" % ", ".join([E] * 6),
             "def gE6L : List Dir := [%s, .shard gE6L7]" % ", ".join([E] * 7), "", "end Strong4Gate"])
    proof_mod("E6Proof", "보조: rank 6 엔트리 %d개의 값 인증과 도달 닫힘." % len(g3), ["Strong4Gate.E6Table"],
              [("gE6_ok", "gE6.all (entryCheck 6 (lookupL gE6E 7) (lookupL gE6L 7)) = true")])
    info["e6"] = (len(g3), sum(1 for _, v in g3 if v), kinds, len(c7), len(l7), len(cs))
    return d, info

if __name__ == "__main__":
    d, info = main()
    import gen_strong4_smoke
    info["smoke"] = gen_strong4_smoke.main(d)
    for k, v in info.items(): print(k, v)
