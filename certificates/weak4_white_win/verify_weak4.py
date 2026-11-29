#!/usr/bin/env python3
"""verify_weak4.py — NoGo 4x4 약해결(빈 판 = 백 필승) 인증 증명서의 독립 검증기.

이 검증기는
  * 오라클 값표(values_3pow16.bin)나 tools/ 의 어떤 코드도 읽지 않는다.
  * 판 위의 게임 트리 탐색(미니맥스)을 하지 않는다.  판 위에서 하는 일은 "증명서가 적어 놓은 수가 합법인가",
    "그 뒤 흑의 합법 응수를 빠짐없이 적었는가", "각 응수가 적힌 대상으로 실제로 가는가"의 확인뿐이다.
  * 단말은 채택 정리로만 닫는다.
      T6   (|A| <= 8)  : Σ8⁺ 서명만 읽는 상향식 집합 연산 (T6 원문 §1–§4 그대로)
      T5.2 (1인 도달)  : σ-반대칭 판에서 흉내 도달 집합 𝓜(P)에 흉내 단수(MA)가 없음

검사 항목 (certificates/weak4_white_win/README.md 와 같은 번호):
  1. 루트(빈 판)의 모든 합법 흑 첫수의 자식(rank 1)이 증명서에 있다.
  2. 각 백 결정 노드에서 지정된 백 수가 합법이고, 그 뒤의 모든 합법 흑 응수가 (D8 대칭 아래) rank + 2 의
     백 결정 노드로 가거나 T6 단말이다.  또는 백 수 직후의 판 자체가 T6 / T5.2 단말이다.
  3. 모든 간선에서 rank 가 정확히 2 늘어난다 (순환 없음).
  4. T6 단말은 T6 의 닫힌식으로, T5.2 단말은 1인 도달로 직접 확인한다.

증명서 줄 형식:
  N0123 r5 ..B./.W../.... /B.W. -> c3 | a1>N0200 b4>T6 ...      (흑 응수마다 대상)
  N0456 r7 <판> -> d2 | T6                                        (백 수 직후 판이 T6 단말: 흑 차례 패)
  N0789 r3 <판> -> b2 | T5.2:rot180                               (백 수 직후 판이 T5.2 단말)
판은 4행(위)부터 1행(아래)까지, 각 행은 a열부터 d열까지. 'B' 흑, 'W' 백, '.' 빈점. 좌표 a1 = a열 1행.

사용법: python verify_weak4.py [certificate.txt]
"""
import sys, time
from itertools import combinations

BLACK, WHITE = 0, 1
N = 16
NB = [0] * N                      # 4x4 격자의 이웃
for _p in range(N):
    _r, _c = divmod(_p, 4)
    if _r > 0: NB[_p] |= 1 << (_p - 4)
    if _r < 3: NB[_p] |= 1 << (_p + 4)
    if _c > 0: NB[_p] |= 1 << (_p - 1)
    if _c < 3: NB[_p] |= 1 << (_p + 1)


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def popcount(m):
    return bin(m).count("1")


# ------------------------------------------------------------------ 규칙 (포획·자살 금지, 패스 없음)
def groups(stones, empty):
    """같은 색 돌의 군과 그 활로: [(군, 활로)]"""
    out, rest = [], stones
    while rest:
        g = rest & -rest
        frontier = g
        while frontier:
            nb = 0
            for p in bits(frontier): nb |= NB[p]
            frontier = nb & stones & ~g
            g |= frontier
        lib = 0
        for p in bits(g): lib |= NB[p]
        out.append((g, lib & empty))
        rest &= ~g
    return out


def valid(bm, wm):
    """유효: 모든 군에 활로가 있다."""
    empty = 0xFFFF & ~(bm | wm)
    return all(lib for _, lib in groups(bm, empty)) and all(lib for _, lib in groups(wm, empty))


def legal_moves(bm, wm, colour):
    """착수 합법 <=> 놓은 뒤의 판이 유효."""
    out = []
    for p in bits(0xFFFF & ~(bm | wm)):
        if valid(bm | 1 << p, wm) if colour == BLACK else valid(bm, wm | 1 << p):
            out.append(p)
    return out


# ------------------------------------------------------------------ 표기와 D8 대칭
def sq(p): return "abcd"[p % 4] + str(p // 4 + 1)
def unsq(s): return "abcd".index(s[0]) + 4 * (int(s[1]) - 1)


def show(bm, wm):
    return "/".join("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4))
                    for r in range(3, -1, -1))


def parse_board(s):
    rows = s.split("/")
    if len(rows) != 4 or any(len(r) != 4 for r in rows): raise ValueError("판 표기 오류: " + s)
    bm = wm = 0
    for i, row in enumerate(rows):
        r = 3 - i
        for c, ch in enumerate(row):
            if ch == "B": bm |= 1 << (r * 4 + c)
            elif ch == "W": wm |= 1 << (r * 4 + c)
            elif ch != ".": raise ValueError("판 표기 오류: " + s)
    return bm, wm


def _d8():
    perms = []
    for k in range(8):
        perm = []
        for p in range(N):
            r, c = divmod(p, 4)
            if k & 4: r, c = c, r                 # 대각 반사
            if k & 1: r = 3 - r                   # 상하 반사
            if k & 2: c = 3 - c                   # 좌우 반사
            perm.append(r * 4 + c)
        perms.append(perm)
    return perms
D8 = _d8()


def image(perm, m):
    r = 0
    for p in bits(m): r |= 1 << perm[p]
    return r


def canonical(bm, wm):
    """D8 궤도의 대표: 3진 부호가 가장 작은 상."""
    best = None
    for perm in D8:
        b, w = image(perm, bm), image(perm, wm)
        code = sum(3 ** p for p in bits(b)) + sum(2 * 3 ** p for p in bits(w))
        if best is None or code < best[0]: best = (code, b, w)
    return best[1], best[2]


# ------------------------------------------------------------------ R+ 자료와 서명 Σ8+ (T2 §2, T3 머리말, T6 §2)
class Signature:
    """Σ8+ = (S_흑, S_백, 크기 4 이하 거짓 기록족 B_흑, B_백, T_흑, T_백, 선수).  활성점은 0..n-1 로 다시 번호 붙인다."""
    __slots__ = ("n", "S", "B", "T", "mover")


def signature(bm, wm, mover):
    empty = 0xFFFF & ~(bm | wm)
    LB = sum(1 << p for p in legal_moves(bm, wm, BLACK))
    LW = sum(1 << p for p in legal_moves(bm, wm, WHITE))
    A = LB | LW                                   # 활성점
    Z = empty & ~A                                # 고정점 Fr(P): 양색 불법인 빈점
    pts = list(bits(A)); idx = {p: i for i, p in enumerate(pts)}
    def loc(m): return sum(1 << idx[p] for p in bits(m))
    sig = Signature(); sig.n = len(pts); sig.mover = mover
    gamma = [loc(NB[p] & A) for p in pts]         # Γ = G[A]
    touch = loc(sum(1 << p for p in pts if NB[p] & Z))      # 고정점에 이웃한 활성점
    sig.S, sig.B, sig.T = [], [], []
    for stones in (bm, wm):
        S = gamma[:]; small = set(); T = touch
        for _, lib in groups(stones, empty):
            if lib & Z:                           # 참 군: 활로의 활성점은 안전점
                T |= loc(lib & A)
            else:                                 # 거짓 군: 활로 집합이 거짓 기록 (lib ⊆ A)
                rec = loc(lib)
                for x in bits(rec): S[x] |= rec & ~(1 << x)          # 지지 간선은 크기와 무관하게 모든 기록에서
                if popcount(rec) <= 4: small.add(rec)                # 집합으로는 크기 4 이하만 보관
        sig.S.append(S); sig.B.append(sorted(small)); sig.T.append(T)
    return sig


# ------------------------------------------------------------------ T6: Σ8+ 만 읽는 상향식 집합 연산
def t6_mover_loses(sig):
    """T6 정리 (4): 루트 패턴 (∅, ∅) ∈ L_n  <=>  선수가 진다.  n = |A| <= 8 이어야 한다."""
    n, X = sig.n, sig.mover
    if n > 8: raise ValueError("T6 정의역 밖: |A| = %d" % n)
    full = (1 << n) - 1
    S, B, T = sig.S, sig.B, sig.T

    def hit(c, W):                                # hit_c(W): 모든 거짓 c 기록이 W 와 만난다
        assert popcount(full & ~W) <= 4           # T6.1(a): 여집합이 4점 이하일 때만 B_c 로 판정된다
        return all(rec & W for rec in B[c])

    def components(c, C):
        rest = C
        while rest:
            g = rest & -rest; frontier = g; nb = 0
            while frontier:
                new = 0
                for v in bits(frontier): nb |= S[c][v]
                new = nb & C & ~g
                g |= new; frontier = new
            rest &= ~g
            yield g, nb & ~g                      # (성분, S_c 이웃)

    def phi(c, C):                                # φ_c(C): 모든 성분이 T_c 와 만나고 hit_c(C)
        return all(g & T[c] for g, _ in components(c, C)) and hit(c, C)

    def anc(c, C, t):                             # anc_c(C, t): S_c[C ∪ {t}] 의 모든 성분이 T_c ∪ {t} 와 만난다
        return all(g & (T[c] | 1 << t) for g, _ in components(c, C | 1 << t))

    def theorem_v(CB, CW):                        # 정리 V: (V1) ∧ (V2), 두 색 모두
        U = full & ~(CB | CW)
        for c, C in ((BLACK, CB), (WHITE, CW)):
            if not hit(c, C | U): return False                                   # (V1)
            if not all((g & T[c]) or (nb & U) for g, nb in components(c, C)): return False   # (V2)
        return True

    def link(x, C):                               # 피난점 링크 H_x(C) (T4 §3).  C 는 상대 y 의 집합.
        y = 1 - x; out = 0
        for t in bits(full & ~C):
            R = full & ~(C | 1 << t)
            if (hit(y, C | 1 << t) and anc(y, C, t) and hit(x, full & ~C) and anc(x, R, t)
                    and not (phi(x, R) and phi(y, C | 1 << t))):
                out |= 1 << t
        return out

    def colour_to_move(k): return X if (n - k) % 2 == 0 else 1 - X

    def patterns(k):                              # Π_k: |M| = floor((n-k)/2), |O| = ceil((n-k)/2)
        d = n - k; a = d // 2; b = d - a
        for mm in combinations(range(n), a):
            M = sum(1 << v for v in mm)
            for oo in combinations([v for v in range(n) if not M >> v & 1], b):
                yield M, sum(1 << v for v in oo)

    V, L = [None] * (n + 1), [None] * (n + 1)
    for k in range(n + 1):
        m = colour_to_move(k)
        V[k] = set()
        for M, O in patterns(k):
            CB, CW = (M, O) if m == BLACK else (O, M)
            if theorem_v(CB, CW): V[k].add((M, O))
        if k >= 1:                                # 그림자 형태: V_k ∖ ∂L_{k-1}
            shadow_form = {(M, O) for M, O in V[k]
                           if not any((O, M | 1 << v) in L[k - 1] for v in bits(full & ~(M | O)))}
        if k == 0:
            L[0] = set(V[0])                                                     # L_0 = V_0
        elif k == 1:
            L[1] = set()
            for M, O in V[1]:
                t = (full & ~(M | O)).bit_length() - 1
                if not (phi(m, M | 1 << t) and phi(1 - m, O)): L[1].add((M, O))
        elif k == 2:
            L[2] = {(M, O) for M, O in V[2] if link(m, O) & ~M == 0}            # H_m(O) ⊆ M
        elif k == 3:
            L[3] = set()
            for M, O in V[3]:
                if all(link(1 - m, M | 1 << v) & ~O != 0                         # H_m̄(M ∪ {v}) ⊄ O
                       for v in bits(full & ~(M | O)) if (O, M | 1 << v) in V[2]):
                    L[3].add((M, O))
        else:
            L[k] = shadow_form                                                   # L_k = V_k ∖ ∂L_{k-1}, k = 4..8
        if 1 <= k <= 3 and L[k] != shadow_form:   # T6 §4: W_k = ∂L_{k-1} 가 k <= 3 에서도 성립해야 한다
            raise AssertionError("T6 §3 닫힌식과 §4 그림자 형태가 수준 %d 에서 다르다" % k)
    return (0, 0) in L[n]


# ------------------------------------------------------------------ T5.2: 1인 도달 (흉내 단수 없음)
SIGMAS = {"rot180": [15 - p for p in range(N)],
          "LR": [(p // 4) * 4 + 3 - p % 4 for p in range(N)],
          "UD": [(3 - p // 4) * 4 + p % 4 for p in range(N)]}
for _name, _s in SIGMAS.items():                  # 고정점 없는 대합 자기동형인지 확인
    assert all(_s[_s[p]] == p and _s[p] != p for p in range(N)), _name
    assert all(image(_s, NB[p]) == NB[_s[p]] for p in range(N)), _name


def t52_mirror_wins(bm, wm, name):
    """σ-반대칭 유효판 (흑 차례) 에서 𝓜(P) 의 어떤 판에도 흉내 단수인 흑 합법수가 없으면 True (T5.2)."""
    s = SIGMAS[name]
    if popcount(bm) != popcount(wm) or image(s, bm) != wm or not valid(bm, wm): return False
    seen, stack = {bm}, [bm]
    while stack:
        b = stack.pop(); w = image(s, b)
        for q in legal_moves(b, w, BLACK):
            b2 = b | 1 << q
            lib = next(l for g, l in groups(b2, 0xFFFF & ~(b2 | w)) if g >> q & 1)
            if lib == 1 << s[q]: return False                 # 흉내 단수 MA: lib(G_q) = {σq}
            if not valid(b2, w | 1 << s[q]): raise AssertionError("T5.1 위반: 흉내 응수가 불법")
            if b2 not in seen: seen.add(b2); stack.append(b2)
    return True


# ------------------------------------------------------------------ 증명서 읽기와 검사
def main():
    try: sys.stdout.reconfigure(errors="replace")       # 콘솔 인코딩에 없는 글자 때문에 멈추지 않도록
    except Exception: pass
    path = sys.argv[1] if len(sys.argv) > 1 else "certificate.txt"
    t0 = time.time()
    errors, nodes, by_board = [], {}, {}
    def err(msg):
        errors.append(msg)
        if len(errors) <= 20: print("오류:", msg)

    for ln, line in enumerate(open(path, encoding="utf-8"), 1):
        line = line.strip()
        if not line or line.startswith("#"): continue
        try:
            head, tail = line.split("|")
            name, rk, board, arrow, mv = head.split()
            if arrow != "->" or rk[0] != "r": raise ValueError("형식")
            bm, wm = parse_board(board)
            nodes[name] = dict(rank=int(rk[1:]), bm=bm, wm=wm, move=unsq(mv), tail=tail.split(), line=ln)
        except Exception as e:
            err("줄 %d: 읽을 수 없음 (%s)" % (ln, e)); continue
        if name in by_board.values(): err("줄 %d: 노드 이름 중복 %s" % (ln, name))
        if (bm, wm) in by_board: err("줄 %d: 같은 판이 두 번 나옴" % ln)
        by_board[(bm, wm)] = name

    stat = dict(nodes=len(nodes), by_rank={}, closed_by_T6_after_white_move=0, closed_by_T52_after_white_move=0,
                expanded=0, reply_edges_to_node=0, reply_edges_to_T6=0, t6_evaluations=0, t52_evaluations=0)
    t6_cache = {}
    def t6_loses(bm, wm, mover):                  # 같은 판을 두 번 계산하지 않기 위한 기억 (판 단위)
        key = (bm, wm, mover)
        if key not in t6_cache:
            stat["t6_evaluations"] += 1
            t6_cache[key] = t6_mover_loses(signature(bm, wm, mover))
        return t6_cache[key]
    def active_count(bm, wm):
        return len(set(legal_moves(bm, wm, BLACK)) | set(legal_moves(bm, wm, WHITE)))

    # 검사 1: 루트
    referenced = set()
    root_moves = legal_moves(0, 0, BLACK)
    for q in root_moves:
        child = canonical(1 << q, 0)
        if child not in by_board: err("루트: 흑 %s 뒤의 판이 증명서에 없음" % sq(q))
        else:
            referenced.add(by_board[child])
            if nodes[by_board[child]]["rank"] != 1: err("루트: 흑 %s 의 자식 rank 가 1 이 아님" % sq(q))

    # 검사 2–4: 각 백 결정 노드
    for name, nd in nodes.items():
        bm, wm, r = nd["bm"], nd["wm"], nd["rank"]
        where = "%s (줄 %d)" % (name, nd["line"])
        stat["by_rank"][r] = stat["by_rank"].get(r, 0) + 1
        if bm & wm or popcount(bm | wm) != r or popcount(bm) != popcount(wm) + 1:
            err(where + ": rank 또는 차례가 판과 맞지 않음 (백 차례여야 함)"); continue
        if not valid(bm, wm): err(where + ": 유효하지 않은 판"); continue
        if canonical(bm, wm) != (bm, wm): err(where + ": D8 대표형이 아님"); continue
        v = nd["move"]
        if v not in legal_moves(bm, wm, WHITE): err(where + ": 백 %s 는 합법수가 아님" % sq(v)); continue
        qb, qw = bm, wm | 1 << v                   # 백 수 직후의 판 Q (흑 차례, rank r + 1)
        tail = nd["tail"]
        if tail == ["T6"]:
            if active_count(qb, qw) > 8: err(where + ": T6 단말이라 했으나 |A| > 8")
            elif not t6_loses(qb, qw, BLACK): err(where + ": T6 에 따르면 흑이 지지 않음")
            stat["closed_by_T6_after_white_move"] += 1
        elif len(tail) == 1 and tail[0].startswith("T5.2:"):
            sname = tail[0][5:]
            stat["t52_evaluations"] += 1
            if sname not in SIGMAS or not t52_mirror_wins(qb, qw, sname): err(where + ": T5.2 조건이 성립하지 않음")
            stat["closed_by_T52_after_white_move"] += 1
        else:
            stat["expanded"] += 1
            listed = {}
            for item in tail:
                try:
                    s, target = item.split(">"); listed[unsq(s)] = target
                except Exception:
                    err(where + ": 응수 항목을 읽을 수 없음 '%s'" % item)
            replies = legal_moves(qb, qw, BLACK)
            if set(listed) != set(replies):
                err(where + ": 흑 응수 목록이 합법수 전체와 다름 (증명서 %s / 실제 %s)" %
                    (sorted(map(sq, listed)), sorted(map(sq, replies))))
            for q in replies:
                target = listed.get(q)
                if target is None: continue
                cb, cw = qb | 1 << q, qw            # 흑 응수 뒤의 판 (백 차례, rank r + 2)
                if target == "T6":
                    stat["reply_edges_to_T6"] += 1
                    if active_count(cb, cw) > 8: err(where + ": 흑 %s 뒤가 T6 단말이라 했으나 |A| > 8" % sq(q))
                    elif t6_loses(cb, cw, WHITE): err(where + ": 흑 %s 뒤, T6 에 따르면 백이 이기지 않음" % sq(q))
                else:
                    stat["reply_edges_to_node"] += 1
                    if target not in nodes: err(where + ": 흑 %s 의 대상 %s 가 없음" % (sq(q), target)); continue
                    tn = nodes[target]
                    if canonical(cb, cw) != (tn["bm"], tn["wm"]):
                        err(where + ": 흑 %s 뒤의 판이 %s 의 판과 (D8 아래) 다름" % (sq(q), target))
                    if tn["rank"] != r + 2: err(where + ": %s 의 rank 가 %d 가 아님" % (target, r + 2))     # 검사 3
                    referenced.add(target)

    unreachable = sorted(set(nodes) - referenced)
    stat["nodes_not_referenced"] = len(unreachable)
    stat["by_rank"] = dict(sorted(stat["by_rank"].items()))
    stat["seconds"] = round(time.time() - t0, 1)
    stat["errors"] = len(errors)
    print("증명서:", path)
    for k, v in stat.items(): print("  %-34s %s" % (k, v))
    if unreachable: print("  (참고) 어디서도 가리키지 않는 노드:", " ".join(unreachable[:10]))
    print("결과:", "통과 (오류 0건)" if not errors else "실패 (오류 %d건)" % len(errors))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
