"""R06 stage A: key classes (S_B, S_W, T_B, T_W, mover) and blocker elements (F_B, F_W) for every 4x4 D8 orbit
(oracle diagnostic measurement, not a proof).  Output: data/r06_classes.pkl
  reps : list of (bm, wm, rank, code, osz, n, mover, key index, (F_B, F_W) canonical element)   code 1 mover WIN / 2 LOSE
  keys : list of (certificate, automorphisms in canonical labels)
Usage: python r06_classes.py [limit]
"""
import pickle, sys, time
from r06_common import load_orbits, decode, datum, local, canon_key, element, automorphisms, TooSymmetric


def main():
    recs = load_orbits()
    if len(sys.argv) > 1: recs = recs[::max(1, len(recs) // int(sys.argv[1]))]
    keyidx, keys, reps, skipped = {}, [], [], 0
    t0 = time.time()
    for k, (i, rank, code, osz) in enumerate(recs):
        if k % 50000 == 0: print(k, round(time.time() - t0), "s", len(keys), flush=True)
        bm, wm = decode(i)
        n, S, F, T, mover, _ = local(datum(bm, wm))
        try:
            cert, perms = canon_key(n, S[0], S[1], T[0], T[1], mover)
        except TooSymmetric:
            skipped += 1
            reps.append((bm, wm, rank, code, osz, n, mover, -1, None)); continue
        if cert not in keyidx:
            keyidx[cert] = len(keys); keys.append((cert, automorphisms(perms)))
        reps.append((bm, wm, rank, code, osz, n, mover, keyidx[cert], element(F, perms)[0]))
    print("orbits", len(reps), "keys", len(keys), "too symmetric (skipped)", skipped, round(time.time() - t0), "s")
    if len(sys.argv) == 1:
        pickle.dump(dict(reps=reps, keys=keys), open("../data/r06_classes.pkl", "wb"))


if __name__ == "__main__":
    main()
