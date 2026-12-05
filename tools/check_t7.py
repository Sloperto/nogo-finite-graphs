"""T7 checks on arbitrary graphs (oracle diagnostic measurement, not a proof).

T7.1  sigma fixed-point-free, v and sigma(v) always in different components (H + H, copies swapped):
      in every sigma-antisymmetric valid position no legal Black move is a mirror-atari, the mirror reply is
      always legal, and (small H) the pure mirror strategy wins / the empty board is a second-player win.
T7.2  sigma with exactly one fixed point c, Black stone on c, antisymmetric elsewhere, White to move:
      after a legal White q, Black sigma(q) is illegal
        <=> some White group of P+W@q has liberty set exactly {sigma q}                      (form W)
        <=> MA: the group of q has liberties {sigma q}, or
            CA: a White group adjacent to c, other than the group of q, has liberties {sigma q}   (form MA|CA)
      checked exhaustively on the 3x3 grid, on random 5x5 positions, and on random one-fixed-point graphs.
      Also: culprit groups are never anything else; pure centre-mirror outcome on 3x3 vs true value.
Usage: python check_t7.py
"""
import random, itertools, sys
from functools import lru_cache
sys.setrecursionlimit(100000)


class G:
    def __init__(self, n, edges):
        self.n = n; self.adj = [0] * n
        for a, b in edges: self.adj[a] |= 1 << b; self.adj[b] |= 1 << a
        self.full = (1 << n) - 1
    def groups(self, stones, empty):
        out = []; rest = stones
        while rest:
            g = rest & -rest; fr = g
            while fr:
                v = (fr & -fr).bit_length() - 1; fr &= fr - 1
                nb = self.adj[v] & stones & ~g; g |= nb; fr |= nb
            rest &= ~g
            lib = 0; t = g
            while t:
                v = (t & -t).bit_length() - 1; t &= t - 1; lib |= self.adj[v]
            out.append((g, lib & empty))
        return out
    def valid(self, bm, wm):
        e = self.full & ~(bm | wm)
        return all(l for _, l in self.groups(bm, e)) and all(l for _, l in self.groups(wm, e))
    def legal(self, bm, wm, col):          # col 0 Black, 1 White
        e = self.full & ~(bm | wm); out = []
        for v in range(self.n):
            if e >> v & 1 and (self.valid(bm | 1 << v, wm) if col == 0 else self.valid(bm, wm | 1 << v)): out.append(v)
        return out
    def components(self):
        comp = [-1] * self.n
        for s in range(self.n):
            if comp[s] >= 0: continue
            st = [s]; comp[s] = s
            while st:
                v = st.pop()
                for u in range(self.n):
                    if self.adj[v] >> u & 1 and comp[u] < 0: comp[u] = s; st.append(u)
        return comp


def bits(m):
    while m:
        b = m & -m; yield b.bit_length() - 1; m ^= b
def img(s, m): return sum(1 << s[v] for v in bits(m))


def solve(g, bm, wm, mover, memo):
    k = (bm, wm, mover)
    if k in memo: return memo[k]
    res = False
    for v in g.legal(bm, wm, mover):
        nb, nw = (bm | 1 << v, wm) if mover == 0 else (bm, wm | 1 << v)
        if not solve(g, nb, nw, 1 - mover, memo): res = True; break
    memo[k] = res
    return res


# ---------------------------------------------------------------- T7.1
def t71(rng, trials):
    st = dict(graphs=0, positions=0, legal_moves=0, ma=0, mirror_illegal=0, mirror_strategy_fail=0, empty_first_player_wins=0, solved=0)
    for _ in range(trials):
        m = rng.randint(2, 5)
        eh = [(a, b) for a in range(m) for b in range(a + 1, m) if rng.random() < rng.uniform(0.3, 0.9)]
        g = G(2 * m, eh + [(a + m, b + m) for a, b in eh])
        s = [v + m if v < m else v - m for v in range(2 * m)]
        comp = g.components()
        assert all(comp[v] != comp[s[v]] for v in range(2 * m))
        st["graphs"] += 1
        @lru_cache(None)
        def mirror_wins(bm):
            wm = img(s, bm)
            for q in g.legal(bm, wm, 0):
                st["legal_moves"] += 1
                b2 = bm | 1 << q; e2 = g.full & ~(b2 | wm)
                lib = next(l for grp, l in g.groups(b2, e2) if grp >> q & 1)
                if lib == 1 << s[q]: st["ma"] += 1
                if not g.valid(b2, wm | 1 << s[q]): st["mirror_illegal"] += 1; return False
                if not mirror_wins(b2): return False
            return True
        # all antisymmetric valid positions (3^m)
        for ch in itertools.product(range(3), repeat=m):
            bm = sum((1 << v) if c == 1 else (1 << s[v]) if c == 2 else 0 for v, c in enumerate(ch))
            wm = img(s, bm)
            if not g.valid(bm, wm): continue
            st["positions"] += 1
            if not mirror_wins(bm): st["mirror_strategy_fail"] += 1
        memo = {}
        st["solved"] += 1
        if solve(g, 0, 0, 0, memo): st["empty_first_player_wins"] += 1
    return st


# ---------------------------------------------------------------- T7.2
def t72_position(g, s, c, bm, wm, st):
    """bm includes c; antisymmetric off c; White to move."""
    e = g.full & ~(bm | wm)
    for q in g.legal(bm, wm, 1):
        st["white_legal_moves"] += 1
        a = s[q]; w2 = wm | 1 << q; e2 = e & ~(1 << q)
        truth_illegal = not g.valid(bm | 1 << a, w2)
        wg = g.groups(w2, e2)
        culprits = [grp for grp, l in wg if l == 1 << a]
        formW = bool(culprits)
        gq = next(grp for grp, l in wg if grp >> q & 1)
        ma = any(grp == gq for grp in culprits)
        ca = any(grp != gq and (g.adj[c] & grp) for grp in culprits)
        other = any(grp != gq and not (g.adj[c] & grp) for grp in culprits)
        st["mirror_illegal"] += truth_illegal
        st["MA"] += ma; st["CA"] += ca; st["MA_and_CA"] += ma and ca
        st["q_adjacent_sigma_q"] += bool(g.adj[q] >> a & 1)
        st["mismatch_formW"] += truth_illegal != formW
        st["mismatch_MA_or_CA"] += truth_illegal != (ma or ca)
        st["culprit_neither_MA_nor_CA"] += other
        # CA stated on P (before q): White group of P adjacent to c, not adjacent to q, liberties {a}
        caP = any((g.adj[c] & grp) and not (g.adj[q] & grp) and l == 1 << a for grp, l in g.groups(wm, e))
        st["mismatch_CA_on_P"] += ca != caP


def new_st():
    return dict(positions=0, white_legal_moves=0, mirror_illegal=0, MA=0, CA=0, MA_and_CA=0, q_adjacent_sigma_q=0,
                mismatch_formW=0, mismatch_MA_or_CA=0, culprit_neither_MA_nor_CA=0, mismatch_CA_on_P=0)


def grid(k):
    n = k * k; ed = []
    for r in range(k):
        for cc in range(k):
            v = r * k + cc
            if cc + 1 < k: ed.append((v, v + 1))
            if r + 1 < k: ed.append((v, v + k))
    return G(n, ed), [n - 1 - v for v in range(n)], n // 2


def t72_grid_exhaustive(k):
    g, s, c = grid(k); st = new_st()
    pairs = sorted({tuple(sorted((v, s[v]))) for v in range(g.n) if v != c})
    for ch in itertools.product(range(3), repeat=len(pairs)):
        bm = 1 << c; wm = 0
        for (p, q), x in zip(pairs, ch):
            if x == 1: bm |= 1 << p; wm |= 1 << q
            elif x == 2: bm |= 1 << q; wm |= 1 << p
        if not g.valid(bm, wm): continue
        st["positions"] += 1
        t72_position(g, s, c, bm, wm, st)
    return st


def t72_random(rng, make, trials):
    st = new_st()
    for _ in range(trials):
        g, s, c = make(rng)
        pairs = sorted({tuple(sorted((v, s[v]))) for v in range(g.n) if v != c})
        for _t in range(40):
            dens = rng.uniform(0.2, 0.95)
            bm = 1 << c; wm = 0
            for p, q in pairs:
                if rng.random() < dens:
                    if rng.random() < 0.5: bm |= 1 << p; wm |= 1 << q
                    else: bm |= 1 << q; wm |= 1 << p
            if not g.valid(bm, wm): continue
            st["positions"] += 1
            t72_position(g, s, c, bm, wm, st)
    return st


def rand_onefixed(rng, cross=True):
    m = rng.randint(2, 7); n = 2 * m + 1; c = 2 * m
    s = [v + m if v < m else v - m for v in range(2 * m)] + [c]
    ed = set()
    p = rng.uniform(0.15, 0.6); px = rng.uniform(0.0, 0.4) if cross else 0.0
    for a in range(m):
        for b in range(a + 1, m):
            if rng.random() < p: ed.add((a, b)); ed.add((a + m, b + m))
        for b in range(a, m):                       # cross edges a ~ sigma(b), symmetric; b == a gives v ~ sigma(v)
            if rng.random() < px:
                ed.add((a, b + m)); ed.add((b, a + m))
        if rng.random() < rng.uniform(0.2, 0.8): ed.add((a, c)); ed.add((a + m, c))
    ed = {(min(a, b), max(a, b)) for a, b in ed if a != b}
    g = G(n, sorted(ed))
    assert all((g.adj[v] >> u & 1) == (g.adj[s[v]] >> s[u] & 1) for v in range(n) for u in range(n))
    return g, s, c


def centre_mirror_3x3():
    g, s, c = grid(3)
    @lru_cache(None)
    def wins(bm, wm):                       # Black (mirror player) wins with pure centre-mirror, White to move
        for q in g.legal(bm, wm, 1):
            if not g.valid(bm | 1 << s[q], wm | 1 << q): return False
            if not wins(bm | 1 << s[q], wm | 1 << q): return False
        return True
    memo = {}
    return dict(pure_centre_mirror_wins_after_Bb2=wins(1 << c, 0),
                true_value_empty_board_first_player_wins=solve(g, 0, 0, 0, memo),
                true_value_after_Bb2_white_to_move_wins=solve(g, 1 << c, 0, 1, memo))


if __name__ == "__main__":
    rng = random.Random(7)
    print("T7.1 (H+H, copies swapped), 400 random H with 2-5 vertices:", t71(rng, 400))
    print("T7.2 3x3 exhaustive:", t72_grid_exhaustive(3))
    print("T7.2 5x5 random centre-antisymmetric positions:", t72_random(rng, lambda r: grid(5), 3000))
    print("T7.2 random one-fixed-point graphs (5-15 vertices):", t72_random(rng, rand_onefixed, 20000))
    print("T7.3 remark: one-fixed-point graphs with no cross edges (v, sigma v separated in G - c):",
          t72_random(rng, lambda r: rand_onefixed(r, False), 8000))
    print("3x3 centre-mirror:", centre_mirror_3x3())
