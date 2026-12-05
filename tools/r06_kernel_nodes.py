"""R06: dump the White decision positions of the R05 weak-solution kernel (ADOPTED horizon, mirror + 1-swap re-pairing),
as D8-canonical (bm, wm, rank).  Output: data/r06_kernel_nodes.json   (oracle diagnostic measurement, not a proof)"""
import json, sys
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import r05_kernel_mirror as KM
from diag_lowrank import PERM, bits, pc
P3 = [3 ** p for p in range(16)]
def canon_rep(bm, wm):
    best = None
    for g in range(8):
        b = sum(1 << PERM[g][p] for p in bits(bm)); w = sum(1 << PERM[g][p] for p in bits(wm))
        i = sum(P3[p] for p in bits(b)) + sum(2 * P3[p] for p in bits(w))
        if best is None or i < best[0]: best = (i, b, w)
    return best[1], best[2]
out = {}
for h in ("ADOPTED", "H8"):
    col = []
    r = KM.run(h, "repair", col)
    print(h, r, flush=True)
    out[h] = dict(summary=r, nodes=[canon_rep(b, w) + (pc(b | w), v) for b, w, v in col])
json.dump(out, open("../data/r06_kernel_nodes.json", "w"))
