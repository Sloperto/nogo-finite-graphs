"""gen_weak4.py -- generator of the weak-solution certificate (uses the solver's table).

The generator chooses White's moves with the solver's table of values and with the strategy search
"180-degree mirroring + one-swap re-pairing" of tools/r05_kernel_mirror.py.  Whether the certificate
is correct is decided by verify_weak4.py, not by the generator; the generator is not verified.

Procedure
  1. tools/r05_kernel_mirror.run("H8", "repair") gives a White strategy; for every D8 class of
     positions only the first decision met is kept (so that the decision is a function of the position).
  2. Starting from the empty board, the closure under these decisions is computed.  If the position
     right after White's move has |A| <= 8 it is written as a T6 terminal; if it is sigma-antisymmetric
     and pure mirroring wins, as a T5.2 terminal; otherwise all legal Black replies are written
     (T6 if |A| <= 8 after the reply, the next node otherwise).
Usage: python gen_weak4.py   ->  certificate.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_weak4 as V
os.chdir(os.path.join(HERE, "..", "..", "tools")); sys.path.insert(0, os.getcwd()); sys.argv = sys.argv[:1]
import r05_kernel_mirror as KM
import mirror_depth as M


def canon_with_move(bm, wm, v=None):
    best = None
    for perm in V.D8:
        b, w = V.image(perm, bm), V.image(perm, wm)
        code = sum(3 ** p for p in V.bits(b)) + sum(2 * 3 ** p for p in V.bits(w))
        if best is None or code < best[0]: best = (code, b, w, perm[v] if v is not None else None)
    return best


def active(bm, wm):
    return len(set(V.legal_moves(bm, wm, 0)) | set(V.legal_moves(bm, wm, 1)))


col = []
summary = KM.run("H8", "repair", col)
dec = {}
for bm, wm, v in col:
    c, b, w, v2 = canon_with_move(bm, wm, v)
    dec.setdefault((b, w), v2)

nodes, queue, fallback = {}, [], 0
for q in V.legal_moves(0, 0, 0):
    queue.append(V.canonical(1 << q, 0))
while queue:
    key = queue.pop()
    if key in nodes: continue
    bm, wm = key
    v = dec.get(key)
    if v is None:                                   # class met by the strategy search only through another history: take a winning move from the table
        fallback += 1
        v = min(p for p in V.legal_moves(bm, wm, 1) if M.val(bm, wm | 1 << p) == 2)
    qb, qw = bm, wm | 1 << v
    if active(qb, qw) <= 8:
        nodes[key] = (v, "T6"); continue
    t52 = next((n for n in V.SIGMAS if V.t52_mirror_wins(qb, qw, n)), None)
    if t52:
        nodes[key] = (v, "T5.2:" + t52); continue
    reps = []
    for q in V.legal_moves(qb, qw, 0):
        cb, cw = qb | 1 << q, qw
        if active(cb, cw) <= 8: reps.append((q, "T6"))
        else:
            ck = V.canonical(cb, cw); reps.append((q, ck)); queue.append(ck)
    nodes[key] = (v, reps)

order = sorted(nodes, key=lambda k: (V.popcount(k[0] | k[1]), sum(3 ** p for p in V.bits(k[0])) + sum(2 * 3 ** p for p in V.bits(k[1]))))
name = {k: "N%04d" % (i + 1) for i, k in enumerate(order)}
out = open(os.path.join(HERE, "certificate.txt"), "w", encoding="utf-8", newline="\n")
out.write("""# Certificate for the weak solution of 4x4 NoGo: on the empty board the second player (White) wins
# One line = one White decision node:   name rank board -> White's move | continuation
#   board: row 4 (top)/row 3/row 2/row 1 (bottom), each row from column a to d.  B Black, W White, . vacancy.  a1 = column a, row 1.  Boards are D8 representatives.
#   "| T6"           : the position right after White's move is a T6 terminal (|A| <= 8, Black to move loses)
#   "| T5.2:<sigma>" : the position right after White's move is a T5.2 terminal (sigma-antisymmetric, no mirror atari in the mirror reachable set)
#   "| a1>N0007 ..." : all legal Black replies after White's move with their targets (the next White decision node, or T6 = after the reply |A| <= 8 and White to move wins)
# Root: on the empty board every legal first move of Black leads to a rank-1 node.
# Verify: python verify_weak4.py certificate.txt
""")
for k in order:
    v, tail = nodes[k]
    t = tail if isinstance(tail, str) else " ".join("%s>%s" % (V.sq(q), tg if tg == "T6" else name[tg]) for q, tg in tail)
    out.write("%s r%d %s -> %s | %s\n" % (name[k], V.popcount(k[0] | k[1]), V.show(*k), V.sq(v), t))
out.close()
print("R05 strategy summary:", summary)
print("certificate nodes:", len(nodes), "fallback decisions:", fallback)
