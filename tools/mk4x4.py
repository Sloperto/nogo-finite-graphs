"""Emit gate8 'G' lines for every 4x4 D8 orbit (data/orbits_all.bin)."""
import struct, sys
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import decode
raw = open(sys.argv[1], "rb").read()
out = sys.stdout
for k in range(0, len(raw), 8):
    i, rank, code, osz, _ = struct.unpack_from("<iBBBB", raw, k)
    bm, wm = decode(i)
    out.write(f"G {bm} {wm} {1 if code == 1 else 2} {osz} {rank}\n")
