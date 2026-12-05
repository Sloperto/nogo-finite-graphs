"""R06 shared helpers (oracle diagnostic measurement, not a proof).

local(d)        : R+ datum of check_rplus.datum -> local form (n, S[2], F[2], T[2], mover, pts)
                  S_c = support graph (Gamma + cliques on the false c-records), as n adjacency masks
canon_key(...)  : canonical form of the "key" (S_B, S_W, T_B, T_W, mover) under relabelling of the active points,
                  with ALL relabellings that attain it (so the automorphism group of the key is available)
element(...)    : canonical image of (F_B, F_W) inside its key class  (= the class of the generalised datum)
"""
import struct, sys
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode
from check_rplus import datum


class TooSymmetric(Exception):
    pass


def load_orbits(path="../data/orbits_all.bin"):
    raw = open(path, "rb").read()
    return [struct.unpack_from("<iBBBB", raw, k)[:4] for k in range(0, len(raw), 8)]   # (id, rank, code, orbit size)


def local(d):
    A = d["A"]; pts = list(bits(A)); idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
    def loc(m):
        r = 0
        for p in bits(m): r |= 1 << idx[p]
        return r
    G = [loc(NB[p] & A) for p in pts]
    F = [sorted(loc(S) for S in d["fal"][c]) for c in (0, 1)]
    S = []
    for c in (0, 1):
        row = G[:]
        for R in F[c]:
            for x in bits(R): row[x] |= R & ~(1 << x)
        S.append(row)
    return n, S, F, [loc(d["T"][0]), loc(d["T"][1])], d["turn"], pts


def relabel(mask, perm):
    r = 0
    while mask:
        low = mask & -mask
        r |= 1 << perm[low.bit_length() - 1]
        mask ^= low
    return r


def canon_key(n, SB, SW, TB, TW, mover, cap=5000):
    """-> (cert, perms).  perms: list of tuples p with p[old] = new, all attaining the minimal certificate."""
    if n == 0:
        return (0, mover), [()]
    nbB = [list(bits(SB[v])) for v in range(n)]
    nbW = [list(bits(SW[v])) for v in range(n)]
    inv = [(TB >> v & 1, TW >> v & 1, len(nbB[v]), len(nbW[v])) for v in range(n)]
    order = sorted(set(inv)); m0 = {s: k for k, s in enumerate(order)}
    col0 = [m0[s] for s in inv]

    def refine(col):
        ncol = len(set(col))
        while True:
            sig = [(col[v], tuple(sorted(col[u] for u in nbB[v])), tuple(sorted(col[u] for u in nbW[v]))) for v in range(n)]
            ss = sorted(set(sig)); m = {s: k for k, s in enumerate(ss)}
            col = [m[s] for s in sig]
            if len(ss) == ncol: return col
            ncol = len(ss)

    best = [None, []]; leaves = [0]

    def search(col):
        col = refine(col)
        if len(set(col)) == n:
            leaves[0] += 1
            if leaves[0] > cap: raise TooSymmetric()
            inv_p = [0] * n
            for v in range(n): inv_p[col[v]] = v
            cert = (relabel(TB, col), relabel(TW, col), tuple(relabel(SB[inv_p[i]], col) for i in range(n)),
                    tuple(relabel(SW[inv_p[i]], col) for i in range(n)))
            if best[0] is None or cert < best[0]: best[0] = cert; best[1] = [tuple(col)]
            elif cert == best[0]: best[1].append(tuple(col))
            return
        cnt = {}
        for c in col: cnt[c] = cnt.get(c, 0) + 1
        cell = min(c for c, k in cnt.items() if k > 1)
        for v in range(n):
            if col[v] == cell:
                search([2 * c + (0 if u == v else 1) for u, c in enumerate(col)])

    search(col0)
    return (n, mover) + best[0], sorted(set(best[1]))


def element(F, perms):
    """canonical (F_B, F_W) image over the given relabellings; also returns the relabelling used."""
    bestv = None
    for p in perms:
        e = (tuple(sorted(relabel(R, p) for R in F[0])), tuple(sorted(relabel(R, p) for R in F[1])))
        if bestv is None or e < bestv[0]: bestv = (e, p)
    return bestv


def automorphisms(perms):
    """automorphisms of the canonical key, as tuples q with q[canonical label] = canonical label."""
    p0 = perms[0]; n = len(p0); out = set()
    for p in perms:
        q = [0] * n
        for v in range(n): q[p0[v]] = p[v]
        out.add(tuple(q))
    return sorted(out)


def dline(n, mover, T, S, F, sig=None):
    parts = ["M" if sig is not None else "D", n, mover, T[0], T[1], len(F[0]), len(F[1])] + list(S[0]) + list(S[1]) + list(F[0]) + list(F[1])
    if sig is not None: parts += list(sig)
    return " ".join(map(str, parts))
