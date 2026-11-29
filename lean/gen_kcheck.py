#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_kcheck.py -- NoGo4 평가기를 검증기의 값 (testdata/vectors.txt) 과 커널에서 대조하는 파일을 만든다.

  Test/KCheckT6.lean   T 벡터 전부: t6MoverLoses / t6MoverWins 의 값이 검증기와 같다 (by decide +kernel)
  Test/KCheckT52.lean  M 벡터 앞의 N 개: t52MirrorWins 의 값이 검증기와 같다

    python gen_kcheck.py [N]        (기본 60)
    python run_budget.py --tag stage1a_kcheck_t6  -- lake env lean Test/KCheckT6.lean
    python run_budget.py --tag stage1a_kcheck_t52 -- lake env lean Test/KCheckT52.lean
"""
import sys
n52 = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rows = [l.split() for l in open("testdata/vectors.txt", encoding="utf-8")]
t = [r for r in rows if r and r[0] == "T"]
m = [r for r in rows if r and r[0] == "M"][:n52]
out = ["-- gen_kcheck.py 가 만든 파일. 손으로 고치지 않는다.", "import NoGo4.T6", "open NoGo4", ""]
for i, r in enumerate(t):
    fn = "t6MoverLoses" if r[4] == "1" else "t6MoverWins"
    out.append("theorem kT_%d : %s %s %s %s = true := by decide +kernel" % (i, fn, r[1], r[2], "true" if r[3] == "1" else "false"))
open("Test/KCheckT6.lean", "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
out = ["-- gen_kcheck.py 가 만든 파일. 손으로 고치지 않는다.", "import NoGo4.T52", "open NoGo4", ""]
for i, r in enumerate(m):
    out.append("theorem kM_%d : t52MirrorWins %s %s = %s := by decide +kernel" % (i, r[1], r[2], "true" if r[3] == "1" else "false"))
open("Test/KCheckT52.lean", "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
print("T6: %d cases (loses %d, wins %d);  T5.2: %d cases (true %d)" % (
    len(t), sum(r[4] == "1" for r in t), sum(r[4] == "0" for r in t), len(m), sum(r[3] == "1" for r in m)))
