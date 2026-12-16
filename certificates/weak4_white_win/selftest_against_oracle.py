"""selftest_against_oracle.py -- self-check of the verifier's components against the solver's table
(a diagnostic measurement that uses the table).

It is not used when the verifier (verify_weak4.py) runs.  Its only purpose is to check separately that
the verifier's implementations of T6 (bottom-up set computation on Sigma8+) and of T5.2 are faithful.
  T6  : on a sample of reachable 4x4 positions with |A| <= 8, t6_mover_loses == (the table says the mover loses)
  T5.2: on sigma-antisymmetric reachable positions, if t52_mirror_wins is true the table also says that the mover (Black) loses
Needs data/values_3pow16.bin and data/orbits_all.bin (see the root README.md, "Solver tables").
Sampling takes every step-th record of orbits_all.bin (indices 0, step, 2*step, ...) before filtering
by |A| <= 8 (so step 12 samples 60,750 of the 728,998 records, of which 54,932 have |A| <= 8).
Usage: python selftest_against_oracle.py [--allow-partial] [sampling step, default 40]
Exit status 0 only if both files have valid framing (a table of 3^16 bytes, integral 8-byte orbit
records, all sampled ids in range), both files match the canonical solver SHA-256 digests (so even
duplicate or altered unsampled records fail, unless --allow-partial is passed), for step 12 the
published 54,932 / 137 pairs on 134 boards / 44 wins on 44 boards match, at least one T6 position
was checked, and there is no T6 mismatch and no T5.2 contradiction.
"""
import hashlib, os, sys, struct, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_weak4 as V
EXPECTED_ORBITS = 728998
EXPECTED_TABLE_SHA256 = "0cb948cf43f65ec887a8442a53e7f641d52b128fd784efc255706330447cf3ec"
EXPECTED_ORBITS_SHA256 = "864fb1d8489faa13f67fe3194bdcb7f7ba0ab49989e597aa4ddcd16f53469661"
def fail(msg):
    print("FAIL:", msg); sys.exit(1)
allow_partial = False
pos_args = []
for arg in sys.argv[1:]:
    if arg == "--allow-partial":
        allow_partial = True
    else:
        pos_args.append(arg)
if len(pos_args) > 1:
    fail("usage: selftest_against_oracle.py [--allow-partial] [sampling step]")
try:
    step = int(pos_args[0]) if pos_args else 40
except ValueError:
    fail("invalid sampling step: %s" % pos_args[0])
data = os.path.join(HERE, "..", "..", "data")
try:
    TBL = open(os.path.join(data, "values_3pow16.bin"), "rb").read()
    raw = open(os.path.join(data, "orbits_all.bin"), "rb").read()
except OSError as e:
    fail("cannot read the solver tables (%s)" % e)
if len(TBL) != 3 ** 16: fail("values_3pow16.bin has %d bytes, expected %d" % (len(TBL), 3 ** 16))
if len(raw) % 8: fail("orbits_all.bin ends with a truncated record")
if step < 1: fail("the sampling step must be positive")
total_orbits = len(raw) // 8
if not allow_partial:
    if total_orbits != EXPECTED_ORBITS:
        fail("orbits_all.bin has %d orbits, expected %d (pass --allow-partial for a subset)" % (total_orbits, EXPECTED_ORBITS))
    tbl_sha = hashlib.sha256(TBL).hexdigest()
    orb_sha = hashlib.sha256(raw).hexdigest()
    if tbl_sha != EXPECTED_TABLE_SHA256:
        fail("values_3pow16.bin SHA-256 %s differs from expected %s (pass --allow-partial to skip)" % (tbl_sha, EXPECTED_TABLE_SHA256))
    if orb_sha != EXPECTED_ORBITS_SHA256:
        fail("orbits_all.bin SHA-256 %s differs from expected %s (pass --allow-partial to skip)" % (orb_sha, EXPECTED_ORBITS_SHA256))
t0 = time.time(); n6 = bad6 = n52 = ok52 = bad52 = 0; byn = {}
n52_boards = set(); ok52_boards = set()
for k in range(0, len(raw), 8 * step):
    i = struct.unpack_from("<I", raw, k)[0]
    if i >= 3 ** 16:
        fail("out-of-range position id %d at orbit record %d" % (i, k // 8))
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
                n52 += 1; n52_boards.add(i)
                if V.t52_mirror_wins(bm, wm, name):
                    ok52 += 1; ok52_boards.add(i)
                    if TBL[i] != 2: bad52 += 1
print("T6  : positions", n6, "by |A|", dict(sorted(byn.items())), "mismatch", bad6)
print("T5.2: antisymmetric pairs", n52, "on", len(n52_boards), "boards, mirror wins", ok52, "on", len(ok52_boards), "boards, contradictions", bad52)
print("seconds", round(time.time() - t0, 1))
if n6 == 0: fail("no position with |A| <= 8 was checked")
if not allow_partial and step == 12 and (n6 != 54932 or n52 != 137 or len(n52_boards) != 134 or ok52 != 44 or len(ok52_boards) != 44):
    fail("step-12 counts (%d, %d/%d, %d/%d) differ from expected (54932, 137/134, 44/44)" %
         (n6, n52, len(n52_boards), ok52, len(ok52_boards)))
if bad6 or bad52: fail("%d T6 mismatches, %d T5.2 contradictions" % (bad6, bad52))
print("PASS")
