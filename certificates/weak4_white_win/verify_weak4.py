#!/usr/bin/env python3
"""verify_weak4.py -- independent verifier of the certificate for the weak solution of 4x4 NoGo
(on the empty board the second player, White, wins).

This verifier
  * reads neither the solver's table of values (values_3pow16.bin) nor any code in tools/;
  * performs no game-tree search (minimax) on the board.  On the board it only checks that the move
    written in the certificate is legal, that the legal Black replies after it are listed without
    omission, and that every reply really leads to the target written for it;
  * closes terminals only by the two theorems below (working labels of the project; Appendix B of
    the paper relates them to its statements):
      T6   (|A| <= 8)           : bottom-up set computation that reads only the signature Sigma8+
                                  (Theorem 3.14 of the paper, the rule for at most eight active vacancies)
      T5.2 (one-player search)  : on a sigma-antisymmetric position, no position of the mirror
                                  reachable set M(P) has a mirror atari (MA) (Theorem 5.5 of the paper)

Checks (same numbering as certificates/weak4_white_win/README.md):
  1. The child (rank 1) of every legal first move of Black at the root (the empty board) is in the certificate.
  2. At every White decision node the prescribed White move is legal, and after it every legal Black
     reply leads (up to D8 symmetry) to a White decision node of rank + 2 or to a T6 terminal.
     Alternatively the position right after the White move is itself a T6 / T5.2 terminal.
  3. The rank increases by exactly 2 along every edge (no cycles).
  4. T6 terminals are checked directly with the closed form of T6, T5.2 terminals by one-player search.

Format of a certificate line:
  N0123 r5 ..B./.W../.... /B.W. -> c3 | a1>N0200 b4>T6 ...      (a target for every Black reply)
  N0456 r7 <board> -> d2 | T6                                    (the position after the White move is a T6 terminal: Black to move loses)
  N0789 r3 <board> -> b2 | T5.2:rot180                           (the position after the White move is a T5.2 terminal)
A board is written from row 4 (top) to row 1 (bottom), each row from column a to column d.
'B' Black, 'W' White, '.' vacancy.  The coordinate a1 is column a, row 1.
Leading and trailing whitespace of a line is ignored, and so are empty lines and lines beginning
with '#'.  The file must be UTF-8; an undecodable byte is reported as a format error.

Usage: python verify_weak4.py [certificate.txt]
"""
import sys, time
from itertools import combinations

BLACK, WHITE = 0, 1
N = 16
NB = [0] * N                      # neighbours on the 4x4 grid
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


# ------------------------------------------------------------------ rules (no capture, no suicide, no pass)
def groups(stones, empty):
    """Groups of the stones of one colour with their liberties: [(group, liberties)]"""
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
    """Valid: every group has a liberty."""
    empty = 0xFFFF & ~(bm | wm)
    return all(lib for _, lib in groups(bm, empty)) and all(lib for _, lib in groups(wm, empty))


def legal_moves(bm, wm, colour):
    """A move is legal <=> the position after it is valid."""
    out = []
    for p in bits(0xFFFF & ~(bm | wm)):
        if valid(bm | 1 << p, wm) if colour == BLACK else valid(bm, wm | 1 << p):
            out.append(p)
    return out


# ------------------------------------------------------------------ notation and D8 symmetry
def sq(p): return "abcd"[p % 4] + str(p // 4 + 1)
def unsq(s):
    if len(s) != 2 or s[0] not in "abcd" or s[1] not in "1234":
        raise ValueError("bad coordinate: " + s)
    return "abcd".index(s[0]) + 4 * (ord(s[1]) - ord("1"))


def show(bm, wm):
    return "/".join("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4))
                    for r in range(3, -1, -1))


def parse_board(s):
    rows = s.split("/")
    if len(rows) != 4 or any(len(r) != 4 for r in rows): raise ValueError("bad board notation: " + s)
    bm = wm = 0
    for i, row in enumerate(rows):
        r = 3 - i
        for c, ch in enumerate(row):
            if ch == "B": bm |= 1 << (r * 4 + c)
            elif ch == "W": wm |= 1 << (r * 4 + c)
            elif ch != ".": raise ValueError("bad board notation: " + s)
    return bm, wm


def _d8():
    perms = []
    for k in range(8):
        perm = []
        for p in range(N):
            r, c = divmod(p, 4)
            if k & 4: r, c = c, r                 # diagonal reflection
            if k & 1: r = 3 - r                   # top-bottom reflection
            if k & 2: c = 3 - c                   # left-right reflection
            perm.append(r * 4 + c)
        perms.append(perm)
    return perms
D8 = _d8()


def image(perm, m):
    r = 0
    for p in bits(m): r |= 1 << perm[p]
    return r


def canonical(bm, wm):
    """Representative of the D8 orbit: the image with the smallest ternary code."""
    best = None
    for perm in D8:
        b, w = image(perm, bm), image(perm, wm)
        code = sum(3 ** p for p in bits(b)) + sum(2 * 3 ** p for p in bits(w))
        if best is None or code < best[0]: best = (code, b, w)
    return best[1], best[2]


# ------------------------------------------------------------------ R+ datum and signature Sigma8+ (T2 section 2, T3 preamble, T6 section 2)
class Signature:
    """Sigma8+ = (S_black, S_white, families B_black, B_white of false records of size <= 4, T_black, T_white, mover).
    The active points are renumbered 0..n-1."""
    __slots__ = ("n", "S", "B", "T", "mover")


def signature(bm, wm, mover):
    empty = 0xFFFF & ~(bm | wm)
    LB = sum(1 << p for p in legal_moves(bm, wm, BLACK))
    LW = sum(1 << p for p in legal_moves(bm, wm, WHITE))
    A = LB | LW                                   # active points
    Z = empty & ~A                                # frozen points Fr(P): vacancies illegal for both colours
    pts = list(bits(A)); idx = {p: i for i, p in enumerate(pts)}
    def loc(m): return sum(1 << idx[p] for p in bits(m))
    sig = Signature(); sig.n = len(pts); sig.mover = mover
    gamma = [loc(NB[p] & A) for p in pts]         # Gamma = G[A]
    touch = loc(sum(1 << p for p in pts if NB[p] & Z))      # active points adjacent to a frozen point
    sig.S, sig.B, sig.T = [], [], []
    for stones in (bm, wm):
        S = gamma[:]; small = set(); T = touch
        for _, lib in groups(stones, empty):
            if lib & Z:                           # true group: the active points among its liberties are safe points
                T |= loc(lib & A)
            else:                                 # false group: its liberty set is a false record (lib is a subset of A)
                rec = loc(lib)
                for x in bits(rec): S[x] |= rec & ~(1 << x)          # support edges come from every record, whatever its size
                if popcount(rec) <= 4: small.add(rec)                # as sets, only records of size <= 4 are kept
        sig.S.append(S); sig.B.append(sorted(small)); sig.T.append(T)
    return sig


# ------------------------------------------------------------------ T6: bottom-up set computation that reads only Sigma8+
def t6_mover_loses(sig):
    """T6, statement (4): the root pattern (empty, empty) is in L_n  <=>  the mover loses.  Requires n = |A| <= 8."""
    n, X = sig.n, sig.mover
    if n > 8: raise ValueError("outside the domain of T6: |A| = %d" % n)
    full = (1 << n) - 1
    S, B, T = sig.S, sig.B, sig.T

    def hit(c, W):                                # hit_c(W): every false record of colour c meets W
        if popcount(full & ~W) > 4:               # T6.1(a): B_c decides this only when the complement has at most 4 points
            raise RuntimeError("hit precondition violated: complement has > 4 points")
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
            yield g, nb & ~g                      # (component, its S_c-neighbours)

    def phi(c, C):                                # phi_c(C): every component meets T_c, and hit_c(C)
        return all(g & T[c] for g, _ in components(c, C)) and hit(c, C)

    def anc(c, C, t):                             # anc_c(C, t): every component of S_c[C + {t}] meets T_c + {t}
        return all(g & (T[c] | 1 << t) for g, _ in components(c, C | 1 << t))

    def theorem_v(CB, CW):                        # Theorem V: (V1) and (V2), for both colours
        U = full & ~(CB | CW)
        for c, C in ((BLACK, CB), (WHITE, CW)):
            if not hit(c, C | U): return False                                   # (V1)
            if not all((g & T[c]) or (nb & U) for g, nb in components(c, C)): return False   # (V2)
        return True

    def link(x, C):                               # refuge link H_x(C) (T4 section 3).  C is a set of the opponent y.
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
        if k >= 1:                                # shadow form: V_k minus the shadow of L_{k-1}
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
        if 1 <= k <= 3 and L[k] != shadow_form:   # T6 section 4: W_k = shadow of L_{k-1} must hold for k <= 3 as well
            raise AssertionError("the closed form of T6 section 3 and the shadow form of section 4 differ at level %d" % k)
    return (0, 0) in L[n]


# ------------------------------------------------------------------ T5.2: one-player search (no mirror atari)
SIGMAS = {"rot180": [15 - p for p in range(N)],
          "LR": [(p // 4) * 4 + 3 - p % 4 for p in range(N)],
          "UD": [(3 - p // 4) * 4 + p % 4 for p in range(N)]}
for _name, _s in SIGMAS.items():                  # check: a fixed-point-free involutive automorphism
    if not all(_s[_s[p]] == p and _s[p] != p for p in range(N)): raise RuntimeError("bad involution: " + _name)
    if not all(image(_s, NB[p]) == NB[_s[p]] for p in range(N)): raise RuntimeError("not an automorphism: " + _name)


def t52_mirror_wins(bm, wm, name):
    """On a sigma-antisymmetric valid position (Black to move): True if no position of M(P) has a legal
    Black move that is a mirror atari (T5.2)."""
    s = SIGMAS[name]
    if popcount(bm) != popcount(wm) or image(s, bm) != wm or not valid(bm, wm): return False
    seen, stack = {bm}, [bm]
    while stack:
        b = stack.pop(); w = image(s, b)
        for q in legal_moves(b, w, BLACK):
            b2 = b | 1 << q
            lib = next(l for g, l in groups(b2, 0xFFFF & ~(b2 | w)) if g >> q & 1)
            if lib == 1 << s[q]: return False                 # mirror atari MA: lib(G_q) = {sigma q}
            if not valid(b2, w | 1 << s[q]): raise AssertionError("T5.1 violated: the mirror reply is illegal")
            if b2 not in seen: seen.add(b2); stack.append(b2)
    return True


# ------------------------------------------------------------------ reading and checking the certificate
def main():
    try: sys.stdout.reconfigure(errors="replace")       # never stop on a character the console cannot encode
    except Exception: pass
    path = sys.argv[1] if len(sys.argv) > 1 else "certificate.txt"
    t0 = time.time()
    errors, nodes, by_board = [], {}, {}
    def err(msg):
        errors.append(msg)
        if len(errors) <= 20: print("error:", msg)

    try:
        with open(path, encoding="utf-8") as f:
            for ln, raw_line in enumerate(f, 1):
                if "\x00" in raw_line:
                    err("line %d: embedded NUL byte" % ln); continue
                line = raw_line.strip()
                if not line or line.startswith("#"): continue
                try:
                    head, tail = line.split("|")
                    name, rk, board, arrow, mv = head.split()
                    if arrow != "->" or len(rk) < 2 or rk[0] != "r" or not rk[1:].isdigit():
                        raise ValueError("format")
                    bm, wm = parse_board(board)
                    rk_val, mv_val = int(rk[1:]), unsq(mv)
                except Exception as e:
                    err("line %d: cannot be read (%s)" % (ln, e)); continue
                if name == "T6" or name.startswith("T5.2:"):
                    err("line %d: reserved node name %s" % (ln, name)); continue
                if name in nodes:
                    err("line %d: duplicate node name %s" % (ln, name)); continue
                if (bm, wm) in by_board:
                    err("line %d: the same board occurs twice" % ln); continue
                nodes[name] = dict(rank=rk_val, bm=bm, wm=wm, move=mv_val, tail=tail.split(), line=ln)
                by_board[(bm, wm)] = name
    except UnicodeDecodeError as e:
        err("the file is not valid UTF-8 (%s)" % e.reason)
    except OSError as e:
        err("cannot read the file (%s)" % e.strerror)
    if errors and not nodes:
        print("certificate:", path)
        print("result: FAIL (%d errors)" % len(errors))
        return 1

    stat = dict(nodes=len(nodes), by_rank={}, closed_by_T6_after_white_move=0, closed_by_T52_after_white_move=0,
                expanded=0, reply_edges_to_node=0, reply_edges_to_T6=0, t6_evaluations=0, t52_evaluations=0)
    t6_cache = {}
    def t6_loses(bm, wm, mover):                  # memo (per board), so that no board is computed twice
        key = (bm, wm, mover)
        if key not in t6_cache:
            stat["t6_evaluations"] += 1
            t6_cache[key] = t6_mover_loses(signature(bm, wm, mover))
        return t6_cache[key]
    def active_count(bm, wm):
        return len(set(legal_moves(bm, wm, BLACK)) | set(legal_moves(bm, wm, WHITE)))

    # check 1: the root
    referenced = set()
    root_moves = legal_moves(0, 0, BLACK)
    for q in root_moves:
        child = canonical(1 << q, 0)
        if child not in by_board: err("root: the board after Black %s is not in the certificate" % sq(q))
        else:
            referenced.add(by_board[child])
            if nodes[by_board[child]]["rank"] != 1: err("root: the child of Black %s does not have rank 1" % sq(q))

    # checks 2-4: every White decision node
    for name, nd in nodes.items():
        bm, wm, r = nd["bm"], nd["wm"], nd["rank"]
        where = "%s (line %d)" % (name, nd["line"])
        stat["by_rank"][r] = stat["by_rank"].get(r, 0) + 1
        if bm & wm or popcount(bm | wm) != r or popcount(bm) != popcount(wm) + 1:
            err(where + ": rank or turn does not fit the board (White must be to move)"); continue
        if not valid(bm, wm): err(where + ": invalid board"); continue
        if canonical(bm, wm) != (bm, wm): err(where + ": not the D8 representative"); continue
        v = nd["move"]
        if v not in legal_moves(bm, wm, WHITE): err(where + ": White %s is not a legal move" % sq(v)); continue
        qb, qw = bm, wm | 1 << v                   # the position Q right after the White move (Black to move, rank r + 1)
        tail = nd["tail"]
        if tail == ["T6"]:
            if active_count(qb, qw) > 8: err(where + ": claimed as a T6 terminal, but |A| > 8")
            elif not t6_loses(qb, qw, BLACK): err(where + ": by T6, Black does not lose")
            stat["closed_by_T6_after_white_move"] += 1
        elif len(tail) == 1 and tail[0].startswith("T5.2:"):
            sname = tail[0][5:]
            stat["t52_evaluations"] += 1
            if sname not in SIGMAS or not t52_mirror_wins(qb, qw, sname): err(where + ": the condition of T5.2 does not hold")
            stat["closed_by_T52_after_white_move"] += 1
        else:
            stat["expanded"] += 1
            listed = {}
            for item in tail:
                parts = item.split(">")
                if len(parts) != 2 or not parts[1] or parts[1].startswith("T5.2:"):
                    err(where + ": cannot read the reply item '%s'" % item); continue
                try:
                    q_idx = unsq(parts[0])
                except Exception:
                    err(where + ": cannot read the reply item '%s'" % item); continue
                if q_idx in listed:
                    err(where + ": duplicate Black reply %s" % sq(q_idx)); continue
                listed[q_idx] = parts[1]
            replies = legal_moves(qb, qw, BLACK)
            if set(listed) != set(replies):
                err(where + ": the list of Black replies differs from the set of legal moves (certificate %s / actual %s)" %
                    (sorted(map(sq, listed)), sorted(map(sq, replies))))
            for q in replies:
                target = listed.get(q)
                if target is None: continue
                cb, cw = qb | 1 << q, qw            # the position after the Black reply (White to move, rank r + 2)
                if target == "T6":
                    stat["reply_edges_to_T6"] += 1
                    if active_count(cb, cw) > 8: err(where + ": after Black %s claimed as a T6 terminal, but |A| > 8" % sq(q))
                    elif t6_loses(cb, cw, WHITE): err(where + ": after Black %s, by T6, White does not win" % sq(q))
                else:
                    stat["reply_edges_to_node"] += 1
                    if target not in nodes: err(where + ": after Black %s the target %s does not exist" % (sq(q), target)); continue
                    tn = nodes[target]
                    if canonical(cb, cw) != (tn["bm"], tn["wm"]):
                        err(where + ": the board after Black %s differs (under D8) from the board of %s" % (sq(q), target))
                    if tn["rank"] != r + 2: err(where + ": the rank of %s is not %d" % (target, r + 2))     # check 3
                    referenced.add(target)

    unreachable = sorted(set(nodes) - referenced)
    stat["nodes_not_referenced"] = len(unreachable)
    stat["by_rank"] = dict(sorted(stat["by_rank"].items()))
    stat["seconds"] = round(time.time() - t0, 1)
    stat["errors"] = len(errors)
    print("certificate:", path)
    for k, v in stat.items(): print("  %-34s %s" % (k, v))
    if unreachable: print("  (note) nodes that nothing points to:", " ".join(unreachable[:10]))
    print("result:", "PASS (0 errors)" if not errors else "FAIL (%d errors)" % len(errors))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
