#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_strong4_smoke.py -- Stage 2a 스모크 테스트 (Strong4Gate/SmokeData, SmokeProof, Audit).

rank 6 엔트리 하나 (선수 패) 를 뿌리로 하는 축소 증명서: 그 엔트리, 그 자식인 rank 7 엔트리와 rank 7 단말,
rank 7 엔트리들의 자식인 rank 8 단말.  샤드별 커널 검사 -> EntOK / LeafOK -> ValCert -> table_value 로
사양 수준의 정리 (Loses (toBoard b w) Color.black) 하나를 얻는다.  gen_strong4_gate.py 가 부른다.
"""
import sys
sys.dont_write_bytecode = True
import strong4_data as sd
from gen_strong4_gate import write, data_mod, children, needed, HEAD, tr, leaf_thms

def pick(d):
    best = None
    for k6 in sorted(d.entries[6]):
        if d.entries[6][k6] != 0: continue
        ch = children(d, 6, k6, 0)
        e7 = sorted({ck for _, ck, kind in ch if kind == "E"})
        l7 = sorted({ck for _, ck, kind in ch if kind == "L"})
        assert all(kind in "EL" for _, _, kind in ch)
        if not e7 or not l7: continue
        l8 = set()
        for k7 in e7:
            v7 = d.entries[7][k7]
            for q, ck, kind in children(d, 7, k7, v7):
                if needed(v7, q): assert kind == "L"; l8.add(ck)
        cand = (len(l8) + len(l7), k6, e7, l7, sorted(l8))
        if best is None or cand[0] < best[0]: best = cand
        if best[0] <= 40: break
    return best

def chain(cons, nil, items):
    s = nil
    for it in reversed(items): s = "(%s %s %s)" % (cons, it, s)
    return s

def main(d):
    _, k6, e7, l7, l8 = pick(d)
    b, w, blk = sd.unkey(k6)
    assert blk
    E = "Dir.empty"
    L = ["/-", "Strong4Gate.SmokeData -- 스모크 테스트의 자료 (축소 증명서).  " + HEAD, "-/", "import NoGo4.StrongCert",
         "namespace Strong4Gate", "open NoGo4", "",
         "/-- rank 6 엔트리 하나: 흑 0x%04X, 백 0x%04X, 흑 차례, 값 0 (흑 패). -/" % (b, w),
         "def sE6 : Tr := " + tr([(k6, 0)]),
         "/-- 그 자식인 rank 7 엔트리 %d개. -/" % len(e7),
         "def sE7 : Tr :=", "  " + tr([(k, d.entries[7][k]) for k in e7]),
         "/-- 그 자식인 rank 7 T6 단말 %d개. -/" % len(l7),
         "def sL7 : Tr :=", "  " + tr([(k, d.leaves[7][k]) for k in l7]),
         "/-- rank 7 엔트리들의 자식인 rank 8 T6 단말 %d개. -/" % len(l8),
         "def sL8 : Tr :=", "  " + tr([(k, d.leaves[8][k]) for k in l8]), "",
         "def sE : List Dir := [%s, .shard sE6, .shard sE7]" % ", ".join([E] * 6),
         "def sL : List Dir := [%s, .shard sL7, .shard sL8]" % ", ".join([E] * 7), "", "end Strong4Gate"]
    write("SmokeData", L)
    emp = "(Dir.empty_allP _)"
    P = ["/-", "Strong4Gate.SmokeProof -- 스모크 테스트: 축소 증명서에서 사양 수준의 정리까지.  " + HEAD, "-/",
         "import Strong4Gate.SmokeData", "namespace Strong4Gate", "open NoGo4", "",
         ] + leaf_thms("s7_", "sL7", [(k, d.leaves[7][k]) for k in l7]) + leaf_thms("s8_", "sL8", [(k, d.leaves[8][k]) for k in l8]) + [
         "theorem sE7_ok : sE7.all (entryCheck 7 (lookupL sE 8) (lookupL sL 8)) = true := by decide +kernel",
         "theorem sE6_ok : sE6.all (entryCheck 6 (lookupL sE 7) (lookupL sL 7)) = true := by decide +kernel", "",
         "theorem sEntOK : EntOK sE sL 0 sE :=",
         "  " + chain("EntOK.cons", "EntOK.nil", [emp] * 6 + ["sE6_ok", "sE7_ok"]), "",
         "theorem sLeafOK : LeafOK sL :=",
         "  " + chain("LeafOK.cons", "LeafOK.nil", [emp] * 7 + ["sL7_ok", "sL8_ok"]), "",
         "/-- 축소 증명서의 값 인증 조건. -/",
         "theorem smokeCert : ValCert 8 (lookupL sE) (lookupL sL) := valCert_of_lists sEntOK sLeafOK", "",
         "/-- 스모크 정리: 흑 0x%04X, 백 0x%04X 인 판에서 흑이 둘 차례면 흑이 진다.  (진술은 NoGo4.Spec 의 Loses 다.) -/" % (b, w),
         "theorem smoke_value : Loses (toBoard 0x%04X 0x%04X) Color.black :=" % (b, w),
         "  (table_value smokeCert 2 6 rfl 0x%04X 0x%04X true 0 (pos_of_okBoard (by decide +kernel))" % (b, w),
         "    (by decide +kernel)).1 rfl", "",
         "/-- 축소 표에서 만든 값 함수.  계산 불가 표시 없이 컴파일된다. -/",
         "def smokeEval : Board → Color → Bool := evalBoardWith (lookupL sE)", "",
         "/-- 커널이 사양의 판 (Pt → Cell) 위에서 값 함수를 계산한다. -/",
         "theorem smoke_eval : smokeEval (toBoard 0x%04X 0x%04X) Color.black = false := by decide +kernel" % (b, w), "",
         "#eval smokeEval (toBoard 0x%04X 0x%04X) Color.black" % (b, w), "", "end Strong4Gate"]
    write("SmokeProof", P)
    names = ["NoGo4.canon_img", "NoGo4.small_img", "NoGo4.leaf_value", "NoGo4.table_value", "NoGo4.reach_covered",
             "NoGo4.strong_sound", "NoGo4.strong_of_lists", "NoGo4.value_iff", "NoGo4.move_label",
             "Strong4Gate.gLeaf_ok", "Strong4Gate.gE7_ok", "Strong4Gate.gE7_agree", "Strong4Gate.gE6_ok", "Strong4Gate.smokeCert",
             "Strong4Gate.smoke_value", "Strong4Gate.smoke_eval"]
    A = ["/-", "Strong4Gate.Audit -- Stage 2a 감사.  " + HEAD, "-/", "import Strong4Gate.SmokeProof",
         "import Strong4Gate.LeafProof", "import Strong4Gate.E7Proof", "import Strong4Gate.E7Agree",
         "import Strong4Gate.E6Proof", "",
         "#print NoGo4.Reachable", "#print NoGo4.StrongValueCorrect", "#print NoGo4.Cert", "#print NoGo4.ValCert"]
    A += ["#check @%s" % n for n in names]
    A += ["#print axioms %s" % n for n in names]
    A += ["#print axioms NoGo4.evalBoardWith", "#print axioms Strong4Gate.smokeEval", "",
          "/-- 일반 정리의 결론이 사양의 명제 그대로임을 다시 확인한다. -/",
          "example {E L : List NoGo4.Dir} (hE : NoGo4.EntOK E L 0 E) (hL : NoGo4.LeafOK L)",
          "    (hroot : (NoGo4.lookupL E 0 (NoGo4.canonKey 0 0 true)).isSome = true) :",
          "    NoGo4.StrongValueCorrect (NoGo4.evalBoardWith (NoGo4.lookupL E)) := NoGo4.strong_of_lists hE hL hroot"]
    write("Audit", A)
    open("Strong4Gate.lean", "w", encoding="utf-8", newline="\n").write(
        "-- Stage 2a: 강해결 게이트 샤드와 스모크 테스트.  gen_strong4_gate.py 가 만든 파일.\nimport Strong4Gate.Audit\n")
    return dict(root="0x%04X/0x%04X" % (b, w), e7=len(e7), l7=len(l7), l8=len(l8))
