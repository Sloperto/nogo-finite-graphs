#!/usr/bin/env python3
"""gen_bench.py -- Lean Stage 0 의 표본 추출기.

  python gen_bench.py vectors   -> testdata/vectors.txt   (파이썬 검증기 값과 Lean 구현의 대조용)
  python gen_bench.py bench     -> Bench/*.lean           (커널 벤치마크 모듈)
  python gen_bench.py stats     -> 표본 구성 요약

채택된 검증기 certificates/weak4_white_win/verify_weak4.py 를 읽기 전용으로 불러 그 함수의 값을 그대로 쓴다.
(바이트코드 캐시를 만들지 않으므로 certificates/ 아래에는 아무것도 쓰지 않는다.)
"""
import os, random, sys
sys.dont_write_bytecode = True
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.normpath(os.path.join(HERE, "..", "certificates", "weak4_white_win"))


def load_verifier():
    spec = importlib.util.spec_from_file_location("verify_weak4", os.path.join(CERT_DIR, "verify_weak4.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


vw = load_verifier()
BLACK, WHITE = vw.BLACK, vw.WHITE


def read_cert():
    nodes, order = {}, []
    for line in open(os.path.join(CERT_DIR, "certificate.txt"), encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"): continue
        head, tail = line.split("|")
        name, rk, board, arrow, mv = head.split()
        bm, wm = vw.parse_board(board)
        nodes[name] = dict(name=name, rank=int(rk[1:]), bm=bm, wm=wm, move=vw.unsq(mv), tail=tail.split())
        order.append(name)
    return nodes, order


def active_count(bm, wm):
    return len(set(vw.legal_moves(bm, wm, BLACK)) | set(vw.legal_moves(bm, wm, WHITE)))


def mask(points):
    return sum(1 << p for p in points)


def key4(bm, wm):
    """4진 열쇠: 점 p 의 자리수가 빈점 0 / 흑 1 / 백 2."""
    return sum(4 ** p for p in vw.bits(bm)) + sum(2 * 4 ** p for p in vw.bits(wm))


def t6_with_levels(bm, wm, mover):
    """검증기의 t6_mover_loses 를 그대로 부르고, 그 안의 V, L (수준별 집합) 의 크기를 함께 돌려준다."""
    sig = vw.signature(bm, wm, mover)
    cap, code = {}, vw.t6_mover_loses.__code__
    def prof(frame, event, arg):
        if event == "return" and frame.f_code is code:
            cap["V"], cap["L"] = frame.f_locals["V"], frame.f_locals["L"]
    sys.setprofile(prof)
    try:
        res = vw.t6_mover_loses(sig)
    finally:
        sys.setprofile(None)
    return res, sig, [(len(cap["V"][k]), len(cap["L"][k])) for k in range(sig.n + 1)]


def cert_items():
    """증명서에서 벤치마크 항목을 뽑는다."""
    nodes, order = read_cert()
    t6_direct, t6_edge, t52, expanded = [], [], [], []
    for name in order:
        nd = nodes[name]
        qb, qw = nd["bm"], nd["wm"] | 1 << nd["move"]
        tail = nd["tail"]
        if tail == ["T6"]:
            t6_direct.append((name, qb, qw))
        elif len(tail) == 1 and tail[0].startswith("T5.2:"):
            t52.append((name, qb, qw, tail[0][5:]))
        else:
            edges, t6m = [], 0
            for item in tail:
                s, target = item.split(">")
                q = vw.unsq(s)
                if target == "T6":
                    t6m |= 1 << q
                    t6_edge.append((name + "_" + s, qb | 1 << q, qw))
                else:
                    edges.append((q, nodes[target]["bm"], nodes[target]["wm"]))
            expanded.append((name, nd["bm"], nd["wm"], nd["rank"], nd["move"], t6m, edges))
    return nodes, order, t6_direct, t6_edge, t52, expanded


# ------------------------------------------------------------------ 대조용 벡터
def cmd_vectors():
    rnd = random.Random(20261126)
    out = []
    nodes, order, t6_direct, t6_edge, t52, expanded = cert_items()

    # (1) 무작위 대국에서 얻은 유효 판
    seen = {}
    for _ in range(500):
        bm = wm = 0; mover = BLACK
        while True:
            seen.setdefault((bm, wm), mover)
            moves = vw.legal_moves(bm, wm, mover)
            if not moves: break
            p = rnd.choice(moves)
            if mover == BLACK: bm |= 1 << p
            else: wm |= 1 << p
            mover = 1 - mover
    boards = sorted(seen)
    for bm, wm in boards:
        cb, cw = vw.canonical(bm, wm)
        out.append("B %d %d %d %d %d %d %d" % (bm, wm, int(vw.valid(bm, wm)), mask(vw.legal_moves(bm, wm, BLACK)),
                                             mask(vw.legal_moves(bm, wm, WHITE)), key4(cb, cw), active_count(bm, wm)))
    # (2) 무작위 마스크 (유효하지 않은 판 포함): 유효성과 정규형 열쇠만
    for _ in range(1500):
        bm = rnd.getrandbits(16); wm = rnd.getrandbits(16) & ~bm
        cb, cw = vw.canonical(bm, wm)
        out.append("X %d %d %d %d" % (bm, wm, int(vw.valid(bm, wm)), key4(cb, cw)))
    # (3) 서명과 T6: 증명서의 모든 T6 평가 + 무작위 판 (|A| <= 8)
    t6_cases = {}
    for name, qb, qw in t6_direct: t6_cases[(qb, qw, BLACK)] = True
    for name, cb, cw in t6_edge: t6_cases[(cb, cw, WHITE)] = True
    n_cert = len(t6_cases)
    small = [(bm, wm) for bm, wm in boards if active_count(bm, wm) <= 8]
    rnd.shuffle(small)
    for bm, wm in small[:350]:
        t6_cases.setdefault((bm, wm, BLACK), False)
        t6_cases.setdefault((bm, wm, WHITE), False)
    n_true = 0
    for (bm, wm, mover), from_cert in sorted(t6_cases.items()):
        res, sig, lv = t6_with_levels(bm, wm, mover)
        n_true += int(res)
        packed = [sum(sig.S[c][i] << (8 * i) for i in range(sig.n)) for c in (BLACK, WHITE)]
        out.append("S %d %d %d %d %d %d %d %d %s %d %s" % (
            bm, wm, sig.n, packed[0], packed[1], sig.T[BLACK], sig.T[WHITE],
            len(sig.B[BLACK]), " ".join(map(str, sig.B[BLACK])) or "-",
            len(sig.B[WHITE]), " ".join(map(str, sig.B[WHITE])) or "-"))
        out.append("T %d %d %d %d %d %s" % (bm, wm, int(mover == BLACK), int(res), sig.n,
                                           " ".join("%d %d" % vl for vl in lv)))
    # (4) T5.2: 증명서의 12개 + 무작위 반대칭 판
    for name, qb, qw, sname in t52:
        assert sname == "rot180"
        out.append("M %d %d %d" % (qb, qw, int(vw.t52_mirror_wins(qb, qw, sname))))
    s = vw.SIGMAS["rot180"]
    m_cases = set()
    for _ in range(400):
        bm = wm = 0
        for _step in range(rnd.randint(1, 5)):
            moves = [q for q in vw.legal_moves(bm, wm, BLACK) if vw.valid(bm | 1 << q, wm | 1 << s[q])]
            if not moves: break
            q = rnd.choice(moves); bm |= 1 << q; wm |= 1 << s[q]
        m_cases.add((bm, wm))
    for bm, wm in sorted(m_cases):
        try: res = int(vw.t52_mirror_wins(bm, wm, "rot180"))
        except AssertionError: res = 0
        out.append("M %d %d %d" % (bm, wm, res))
    # (5) 1-ply 노드 검사: 전개 노드 전부 (기대값 1) + 변조본 (기대값 0)
    def node_line(bm, wm, r, v, t6m, edges, expect):
        return "N %d %d %d %d %d %d %s %d" % (bm, wm, r, v, t6m, len(edges),
                                              " ".join("%d %d %d" % e for e in edges) or "-", expect)
    for i, (name, bm, wm, r, v, t6m, edges) in enumerate(expanded):
        out.append(node_line(bm, wm, r, v, t6m, edges, 1))
        if i % 3 == 0 and edges:
            occupied = next(p for p in range(16) if (bm | wm) >> p & 1)
            out.append(node_line(bm, wm, r, occupied, t6m, edges, 0))                  # 백 수가 돌 위
            out.append(node_line(bm, wm, r, v, t6m, edges[1:], 0))                     # 응수 하나 빠짐
            other = expanded[(i + 7) % len(expanded)]
            bad = [(edges[0][0], other[1], other[2])] + edges[1:]
            out.append(node_line(bm, wm, r, v, t6m, bad, 0))                           # 대상 판이 다름
            out.append(node_line(bm, wm, r + 2, v, t6m, edges, 0))                     # rank 가 다름
            for perm in vw.D8[1:]:
                b2, w2 = vw.image(perm, bm), vw.image(perm, wm)
                if (b2, w2) != (bm, wm):                                               # 정규형이 아닌 판
                    e2 = [(perm[q], tb, tw) for q, tb, tw in edges]
                    out.append(node_line(b2, w2, r, perm[v], vw.image(perm, t6m), e2, 0)); break
    os.makedirs(os.path.join(HERE, "testdata"), exist_ok=True)
    path = os.path.join(HERE, "testdata", "vectors.txt")
    with open(path, "w", encoding="ascii", newline="\n") as f:
        f.write("\n".join(out) + "\n")
    kinds = {}
    for line in out: kinds[line[0]] = kinds.get(line[0], 0) + 1
    print("wrote", path, kinds, "| T6 cases:", len(t6_cases), "(certificate %d)" % n_cert, "mover loses:", n_true)


# ------------------------------------------------------------------ 벤치마크 모듈
HEADER = "import NoGoBench\nopen NoGo\n\n"


def hx(m): return "0x%04X" % m


def write_module(name, lines, note):
    os.makedirs(os.path.join(HERE, "Bench"), exist_ok=True)
    path = os.path.join(HERE, "Bench", name + ".lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("-- " + note + "\n-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.\n" + HEADER + "\n".join(lines) + "\n")
    return path


def t6_direct_sorted():
    """|A| 가 큰 것부터 (같으면 증명서 순서), 같은 판은 한 번만."""
    nodes, order, t6_direct, t6_edge, t52, expanded = cert_items()
    seen, items = set(), []
    for name, qb, qw in t6_direct:
        if (qb, qw) in seen: continue
        seen.add((qb, qw))
        items.append((active_count(qb, qw), name, qb, qw))
    items.sort(key=lambda t: -t[0])
    return items


def cmd_bench():
    nodes, order, t6_direct, t6_edge, t52, expanded = cert_items()
    made = []
    made.append(write_module("B0", ["theorem b0 : nz 1 = true := by decide +kernel"],
                             "B0: 기준선 (라이브러리 불러오기 + 자명한 정리 하나)"))
    items = t6_direct_sorted()
    def t6_line(prefix, fn):
        return lambda t: "theorem %s_%s : %s %s %s true = true := by decide +kernel" % (prefix, t[1], fn, hx(t[2]), hx(t[3]))
    for k in (1, 10, 50):
        made.append(write_module("B1_n%d" % k, list(map(t6_line("b1", "t6MoverLoses"), items[:k])),
                                 "B1: T6 단말 %d개 (|A| = 8 인 것부터; 백 수 직후의 판, 흑 차례 패)" % k))
    made.append(write_module("B1s_n1", [
        "theorem b1s_%s : t6MoverLosesS %s %s true = true := by decide +kernel" % (t[1], hx(t[2]), hx(t[3]))
        for t in items[:1]], "B1 비교: 스칼라 표현(패턴을 하나씩 순회)으로 T6 단말 1개"))
    made.append(write_module("B1_edge32", [
        "theorem b1e_%s : t6MoverWins %s %s false = true := by decide +kernel" % (name, hx(cb), hx(cw))
        for name, cb, cw in t6_edge], "B1 보충: 응수 간선의 T6 단말 32개 전부 (백 차례, 백이 지지 않음)"))
    made.append(write_module("B2_n1", [
        "theorem b2_%s : t52MirrorWins %s %s = true := by decide +kernel" % (name, hx(qb), hx(qw))
        for name, qb, qw, sname in t52[:1]], "B2: T5.2 (rot180) 단말 1개"))
    made.append(write_module("B2_n12", [
        "theorem b2_%s : t52MirrorWins %s %s = true := by decide +kernel" % (name, hx(qb), hx(qw))
        for name, qb, qw, sname in t52], "B2: T5.2 (rot180) 단말 12개 전부"))
    def node_thm(t):
        name, bm, wm, r, v, t6m, edges = t
        es = ", ".join("Edge.mk %d %s %s" % (q, hx(tb), hx(tw)) for q, tb, tw in edges)
        return "theorem b3_%s : nodeCheck %s %s %d %d %s [%s] = true := by decide +kernel" % (
            name, hx(bm), hx(wm), r, v, hx(t6m), es)
    for k in (50, 200):
        made.append(write_module("B3_n%d" % k, list(map(node_thm, expanded[:k])),
                                 "B3: 전개 노드 1-ply 검사 %d개 (증명서 순서)" % k))
    for p in made: print("wrote", os.path.relpath(p, HERE))


def cmd_stats():
    nodes, order, t6_direct, t6_edge, t52, expanded = cert_items()
    items = t6_direct_sorted()
    hist = {}
    for n, *_ in items: hist[n] = hist.get(n, 0) + 1
    print("nodes", len(order), "| T6 direct", len(t6_direct), "(distinct boards %d)" % len(items),
          "| T6 edges", len(t6_edge), "| T5.2", len(t52), "| expanded", len(expanded))
    print("|A| histogram of distinct direct T6 boards:", dict(sorted(hist.items())))
    eh = {}
    for name, cb, cw in t6_edge:
        n = active_count(cb, cw); eh[n] = eh.get(n, 0) + 1
    print("|A| histogram of T6 reply edges:", dict(sorted(eh.items())))
    ne = [len(t[6]) for t in expanded]
    print("expanded nodes: reply edges to nodes total", sum(ne), "max", max(ne), "mean %.2f" % (sum(ne) / len(ne)))
    print("expanded by rank:", {r: sum(1 for t in expanded if t[3] == r) for r in sorted({t[3] for t in expanded})})
    print("first 50 / 200 expanded: edges", sum(ne[:50]), "/", sum(ne[:200]))
    print("T5.2 empties:", [16 - bin(qb | qw).count("1") for _, qb, qw, _ in t52])


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "vectors": cmd_vectors()
    elif cmd == "bench": cmd_bench()
    elif cmd == "stats": cmd_stats()
    else: sys.exit(__doc__)
