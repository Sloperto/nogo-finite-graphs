"""R05-2c: free-choice DP seeded with the mirror strategy's decision positions (reuse bias) (oracle diagnostic measurement)."""
import sys, json
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import mirror_depth as M, r05_kernel as K
from diag_lowrank import bits, pc
def antisym_reply(bm, wm):
    # position-only mirror preference: a winning move making the position rot180-antisymmetric, if any
    for v in bits(M.info(bm, wm)[2]):
        w2 = wm | 1 << v
        if sum(1 << (15 - p) for p in bits(bm)) == w2: return v
    return None
out = {}
for h in ("ADOPTED", "H8"):
    # seed: all positions (D8 keys) of a pure antisymmetry-preferring run
    r0 = K.solve(h, "D8", iters=1, prefer=antisym_reply)
    out[f"{h}/prefer-antisym"] = r0
    out[f"{h}/prefer-antisym+reweight"] = K.solve(h, "D8", iters=5, prefer=antisym_reply)
    out[f"{h}/prefer-antisym+reweight/R+"] = K.solve(h, "R+", iters=5, prefer=antisym_reply)
json.dump(out, open("../data/r05_kernel_seed.json", "w"), indent=1)
