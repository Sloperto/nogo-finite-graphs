"""Geometry of the mirror-strategy exceptions found by mirror_depth.run_framed (oracle diagnostic measurement)."""
import sys
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import mirror_depth as M
from diag_lowrank import NB, bits, sq, groups, pc
def dist(a, b): return abs(a // 4 - b // 4) + abs(a % 4 - b % 4)
for h in ("H9",):
    for pol in ("first",):
        total, exc, nodesW = M.run_framed(h, pol)
        print(h, pol, "exceptions", len(exc), "white nodes", sum(nodesW.values()))
        g = Counter(); rep = Counter(); kinds = Counter(); first_dev = Counter()
        for r, bm, wm, q, v, cause, symb, wins in exc:
            m = 15 - q
            g[("d(v,mirror)", dist(v, m))] += 1
            g[("v adjacent to q", bool(NB[q] >> v & 1))] += 1
            g[("v adjacent to own White stone", bool(NB[v] & wm))] += 1
            E = ~(bm | wm) & 0xFFFF
            # does v sit on the last liberty pair of the Black group of q (atari-type reply)?
            lib_q = next(lib for grp, lib in groups(bm, E) if grp >> q & 1)
            g[("v in liberties of q's group", bool(lib_q >> v & 1))] += 1
            g[("|libs of q's group|", pc(lib_q))] += 1
            kinds[(cause, symb)] += 1
            if symb: first_dev[(r, len(wins))] += 1
        for k in sorted(g): print("  ", k, g[k])
        print("  cause x symmetric-before:", dict(kinds))
        print("  symmetric-origin exceptions by (rank, number of winning replies):", dict(sorted(first_dev.items())))
