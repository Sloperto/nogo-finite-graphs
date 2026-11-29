#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_weak4.py -- Stage 1b: 4x4 약해결 증명서 935노드를 Lean 정리로 옮긴다 (Weak4/).

증명서와 검증기는 읽기만 한다 (gen_bench.cert_items 를 통해, 바이트코드 기록 없음).
노드마다 정리 하나 (Weak4.win_Nxxxx : WhiteWins b w) 를 만들고, 상향식으로 샤드에 나눈다.

    Weak4/R7_01 .. R7_NN   rank 7 T6 단말            (샤드당 R7_SIZE 개 이하)
    Weak4/R5T              rank 5 T5.2 단말
    Weak4/R5_01 .. R5_NN   rank 5 전개 노드          (샤드당 R5_SIZE 개 이하)
    Weak4/R3               rank 3 전개 노드
    Weak4/Main             rank 1 전개 노드 + 루트 정리 nogo4x4_weak_solution
    Weak4/Audit            #check / #print axioms
    Weak4.lean             라이브러리 루트

이 생성기는 신뢰 대상이 아니다: 생성된 정리는 전부 Lean 커널이 검사한다.
판 위의 조건은 모두 Bool 등식이고 by decide +kernel (순수 커널 계산) 로 닫는다.

    python gen_weak4.py            # Weak4/ 와 Weak4.lean, weak4_shards.txt 를 쓴다
"""
import os, sys
sys.dont_write_bytecode = True
import gen_bench as g
vw = g.vw

R7_SIZE = 56
R5_SIZE = 43
OUT = "Weak4"

def hx(x): return "0x%04X" % x

def chunks(xs, size):
    k = -(-len(xs) // size)                      # 샤드 수
    base, extra = divmod(len(xs), k)
    out, i = [], 0
    for j in range(k):
        n = base + (1 if j < extra else 0)
        out.append(xs[i:i + n]); i += n
    return out

def main():
    nodes, order, t6_direct, t6_edge, t52, expanded = g.cert_items()
    kind = {n: "t6" for n, _, _ in t6_direct}
    kind.update({n: "t52" for n, _, _, _ in t52})
    exp = {e[0]: e for e in expanded}
    kind.update({n: "exp" for n in exp})
    assert len(kind) == len(order) == len(set(order))
    name_of = {}
    for n in order:
        key = (nodes[n]["bm"], nodes[n]["wm"])
        assert key not in name_of, "같은 판의 노드가 둘"
        name_of[key] = n
    by = lambda r, k: sorted(n for n in order if nodes[n]["rank"] == r and kind[n] == k)
    for n in order:
        assert (nodes[n]["rank"], kind[n]) in ((7, "t6"), (5, "exp"), (5, "t52"), (3, "exp"), (1, "exp")), n

    shards = []                                   # (모듈 이름, 설명, 노드 목록)
    for i, c in enumerate(chunks(by(7, "t6"), R7_SIZE), 1):
        shards.append(("R7_%02d" % i, "rank 7 T6 단말", c))
    shards.append(("R5T", "rank 5 T5.2 단말", by(5, "t52")))
    for i, c in enumerate(chunks(by(5, "exp"), R5_SIZE), 1):
        shards.append(("R5_%02d" % i, "rank 5 전개 노드", c))
    shards.append(("R3", "rank 3 전개 노드", by(3, "exp")))
    shards.append(("Main", "rank 1 전개 노드와 루트", by(1, "exp")))
    shard_of = {n: m for m, _, ns in shards for n in ns}
    assert len(shard_of) == len(order)

    def node_lines(n):
        nd = nodes[n]
        b, ww, v, k = nd["bm"], nd["wm"], nd["move"], kind[n]
        deps, L = set(), []
        if k in ("t6", "t52"):
            lem = "node_of_t6" if k == "t6" else "node_of_t52"
            L.append("theorem win_%s : WhiteWins %s %s :=" % (n, hx(b), hx(ww)))
            L.append("  %s (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)" % (lem, v))
            return L, deps
        name, bm, wm, rank, mv, t6m, edges = exp[n]
        emap = {}
        for q, tb, tw in edges:
            assert q not in emap and not (t6m >> q & 1)
            emap[q] = (tb, tw)
        L.append("theorem win_%s : WhiteWins %s %s :=" % (n, hx(b), hx(ww)))
        L.append("  node_of_edges' (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>" % mv)
        L.append("    forall16")
        for q in range(16):
            if q in emap:
                tb, tw = emap[q]
                t = name_of[(tb, tw)]
                assert nodes[t]["rank"] == rank + 2
                deps.add(shard_of[t])
                L.append("      (edge_of_node (tb := %s) (tw := %s) (by decide +kernel) win_%s)" % (hx(tb), hx(tw), t))
            elif t6m >> q & 1:
                L.append("      (edge_of_t6 hq (by decide) (by decide +kernel))")
            else:
                L.append("      (edge_illegal (by decide +kernel))")
        L[-1] += ")"
        return L, deps

    def root_lines():
        r1 = {vw.canonical(nodes[n]["bm"], nodes[n]["wm"]): n for n in by(1, "exp")}
        L = ["theorem nogo4x4_weak_solution : NoGo4.WeakSolution4x4 :=", "  NoGo4.root_of_edges", "    (NoGo4.forall16"]
        for q in range(16):
            t = r1[vw.canonical(1 << q, 0)]
            L.append("      (NoGo4.edge_of_node (tb := %s) (tw := %s) (by decide +kernel) Weak4.win_%s)"
                     % (hx(nodes[t]["bm"]), hx(nodes[t]["wm"]), t))
        L[-1] += ")"
        return L

    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        if f.endswith(".lean"): os.remove(os.path.join(OUT, f))
    total = 0
    for mod, desc, ns in shards:
        body, deps = [], set()
        for n in ns:
            L, d = node_lines(n)
            body += L + [""]; deps |= d
        deps.discard(mod)
        out = ["/-", "Weak4.%s -- %s %d개 (%s .. %s).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다." % (
                   mod, desc, len(ns), ns[0], ns[-1]),
               "출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.", "-/",
               "import NoGo4.Cert"]
        out += ["import Weak4.%s" % d for d in sorted(deps)]
        out += ["namespace Weak4", "open NoGo4", ""] + body + ["end Weak4"]
        if mod == "Main":
            out += ["", "/-- 4x4 NoGo 약해결: 빈 판 (흑 차례) 에서 흑이 진다.  진술은 NoGo4.Spec 의 규칙만 쓴다. -/"] + root_lines()
        open(os.path.join(OUT, mod + ".lean"), "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
        total += len(ns)
    assert total == len(order) == 935
    audit = ["/-", "Weak4.Audit -- Stage 1b 최종 감사.  gen_weak4.py 가 만든 파일.", "-/", "import Weak4.Main", "",
             "#check @nogo4x4_weak_solution", "#print axioms nogo4x4_weak_solution", "",
             "/-- 타입이 정확히 NoGo4.WeakSolution4x4 임을 다시 확인한다 (다르면 여기서 빌드가 실패한다). -/",
             "example : NoGo4.WeakSolution4x4 := nogo4x4_weak_solution", "",
             "#print NoGo4.WeakSolution4x4", "#print NoGo4.BlackLoses"]
    open(os.path.join(OUT, "Audit.lean"), "w", encoding="utf-8", newline="\n").write("\n".join(audit) + "\n")
    open("Weak4.lean", "w", encoding="utf-8", newline="\n").write(
        "-- Stage 1b: 4x4 약해결 935노드의 형식 증명.  gen_weak4.py 가 만든 파일.\nimport Weak4.Audit\n")
    open("weak4_shards.txt", "w", encoding="utf-8", newline="\n").write(
        "".join("%s %d\n" % (m, len(ns)) for m, _, ns in shards) + "Audit 0\n")
    for m, d, ns in shards: print("Weak4.%-6s %-22s %3d" % (m, d, len(ns)))
    print("nodes %d, shards %d" % (total, len(shards)))

if __name__ == "__main__":
    main()
