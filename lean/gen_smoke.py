#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_smoke.py -- Stage 1a 스모크 테스트 (NoGo4/Smoke.lean) 를 증명서에서 만든다.

rank 5 전개 노드 하나와 그 응수가 가는 rank 7 단말 노드 전부, 그리고 T5.2 단말 하나를 정리로 옮긴다.
증명서와 검증기는 읽기만 한다 (gen_bench.cert_items 를 통해).

    python gen_smoke.py [전개 노드 이름]      (기본 N0037)
"""
import sys
sys.dont_write_bytecode = True
import gen_bench as g

def hx(x): return "0x%04X" % x

def main():
    target = sys.argv[1] if len(sys.argv) > 1 else "N0037"
    nodes, order, t6_direct, t6_edge, t52, expanded = g.cert_items()
    kind = {n: "t6" for n, _, _ in t6_direct}
    kind.update({n: "t52" for n, _, _, _ in t52})
    name_of = {(nodes[n]["bm"], nodes[n]["wm"]): n for n in order}
    exp = {e[0]: e for e in expanded}
    name, bm, wm, rank, mv, t6m, edges = exp[target]
    out = []
    w = out.append
    w("/-")
    w("NoGo4.Smoke -- Stage 1a 스모크 테스트.  gen_smoke.py 가 만든 파일. 손으로 고치지 않는다.")
    w("")
    w("증명서 (certificates/weak4_white_win/certificate.txt) 의 rank %d 전개 노드 %s 와, 그 응수가 가는" % (rank, name))
    w("rank 7 단말 노드 전부, 그리고 T5.2 단말 노드 하나를 정리로 옮긴다.")
    w("판 위의 조건은 전부 by decide +kernel (순수 커널 계산) 로 닫는다.")
    w("-/")
    w("import NoGo4.Cert")
    w("namespace NoGo4.Smoke")
    w("open NoGo4")
    w("")
    def terminal(n):
        nd = nodes[n]
        b, ww, v = nd["bm"], nd["wm"], nd["move"]
        k = kind[n]
        lem = "node_of_t6" if k == "t6" else "node_of_t52"
        w("/-- %s (rank %d, %s 단말): 백 %d. -/" % (n, nd["rank"], "T6" if k == "t6" else "T5.2", v))
        w("theorem win_%s : WhiteWins %s %s :=" % (n, hx(b), hx(ww)))
        w("  %s (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)" % (lem, v))
        w("")
    targets = []
    for q, tb, tw in edges:
        n = name_of[(tb, tw)]
        if n not in targets: targets.append(n)
    for n in sorted(targets):
        assert n in kind, "응수 대상 %s 가 단말이 아니다" % n
        terminal(n)
    extra = [n for n, _, _, _ in t52 if n not in targets][:1]
    for n in extra: terminal(n)
    emap = {q: (tb, tw) for q, tb, tw in edges}
    w("/-- %s (rank %d, 전개 노드): 백 %d.  흑의 응수 16개를 하나씩 처리한다. -/" % (name, rank, mv))
    w("theorem win_%s : WhiteWins %s %s :=" % (name, hx(bm), hx(wm)))
    w("  node_of_edges' (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>" % mv)
    w("    forall16")
    for q in range(16):
        if q in emap:
            tb, tw = emap[q]
            w("      (edge_of_node (tb := %s) (tw := %s) (by decide +kernel) win_%s)" % (hx(tb), hx(tw), name_of[(tb, tw)]))
        elif t6m >> q & 1:
            w("      (edge_of_t6 hq (by decide) (by decide +kernel))")
        else:
            w("      (edge_illegal (by decide +kernel))")
    out[-1] += ")"
    w("")
    w("end NoGo4.Smoke")
    open("NoGo4/Smoke.lean", "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
    print("NoGo4/Smoke.lean: %s (rank %d), terminals %d (+%d T5.2), node edges %d, T6 edges %d" % (
        name, rank, len(targets), len(extra), len(edges), bin(t6m).count("1")))

if __name__ == "__main__":
    main()
