"""selftest_against_oracle.py -- self-check of the verifier's components against the solver's table
(a diagnostic measurement that uses the table).

It is not used when the verifier (verify_weak4.py) runs.  Its only purpose is to check separately that
the verifier's implementations of T6 (bottom-up set computation on Sigma8+) and of T5.2 are faithful.
  T6  : on a sample of reachable 4x4 positions with |A| <= 8, t6_mover_loses == (the table says the mover loses)
  T5.2: on sigma-antisymmetric reachable positions, if t52_mirror_wins is true the table also says that the mover (Black) loses
Needs data/values_3pow16.bin and data/orbits_all.bin (see the root README.md, "Solver tables").
Usage: python selftest_against_oracle.py [sampling step, default 40]
"""
import os, sys, struct, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_weak4 as V
step = int(sys.argv[1]) if len(sys.argv) > 1 else 40
data = os.path.join(HERE, "..", "..", "data")
TBL = open(os.path.join(data, "values_3pow16.bin"), "rb").read()
raw = open(os.path.join(data, "orbits_all.bin"), "rb").read()
t0 = time.time(); n6 = bad6 = n52 = ok52 = bad52 = 0; byn = {}
for k in range(0, len(raw), 8 * step):
    i = struct.unpack_from("<i", raw, k)[0]
    bm = wm = 0; x = i
    for p in range(16):
        d = x % 3; x //= 3
        if d == 1: bm |= 1 << p
        elif d == 2: wm |= 1 << p
    mover = 0 if V.popcount(bm) == V.popcount(wm) else 1
    sig = V.signature(bm, wm, mover)
    if sig.n <= 8:
        n6 += 1; byn[sig.n] = byn.get(sig.n, 0) + 1
        if V.t6_mover_loses(sig) != (TBL[i] == 2): bad6 += 1
    if mover == 0:
        for name in V.SIGMAS:
            if V.image(V.SIGMAS[name], bm) == wm:
                n52 += 1
                if V.t52_mirror_wins(bm, wm, name):
                    ok52 += 1
                    if TBL[i] != 2: bad52 += 1
print("T6  : positions", n6, "by |A|", dict(sorted(byn.items())), "mismatch", bad6)
print("T5.2: antisymmetric positions", n52, "mirror wins", ok52, "contradictions", bad52)
print("seconds", round(time.time() - t0, 1))
