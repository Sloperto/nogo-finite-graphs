"""gen_strong4.py -- generator of the strong-solution certificate (uses the solver's tables).

From the table of values (data/values_3pow16.bin) and the list of D8 classes (data/orbits_all.bin) it writes,
for every D8 representative of rank 0-7 with |A| >= 9,
  "<rank> <board> -> W <one winning move>"   if the mover wins,
  "<rank> <board> -> L"                      if the mover loses.
Whether the certificate is correct is decided by verify_strong4.c; the generator is not verified.
Usage: python gen_strong4.py   ->  certificate.txt
"""
import os, struct, sys
HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(os.path.join(HERE, "..", "..", "tools")); sys.path.insert(0, os.getcwd()); sys.argv = sys.argv[:1]
import mirror_depth as M
from diag_lowrank import bits, decode

def show(bm, wm):
    return "/".join("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4)) for r in range(3, -1, -1))
def sq(p): return "abcd"[p % 4] + str(p // 4 + 1)

raw = open("../data/orbits_all.bin", "rb").read()
rows = []
for k in range(0, len(raw), 8):
    i, rank, code, osz, _ = struct.unpack_from("<iBBBB", raw, k)
    if rank > 7: continue
    bm, wm = decode(i)
    a, _, legal = M.info(bm, wm)
    if a < 9: continue
    if code == 1:
        black = M.pc(bm) == M.pc(wm)
        v = next(p for p in bits(legal) if M.val(bm | 1 << p, wm) == 2) if black else next(p for p in bits(legal) if M.val(bm, wm | 1 << p) == 2)
        rows.append((rank, i, "%d %s -> W %s" % (rank, show(bm, wm), sq(v))))
    else:
        rows.append((rank, i, "%d %s -> L" % (rank, show(bm, wm))))
rows.sort()
with open(os.path.join(HERE, "certificate.txt"), "w", encoding="utf-8", newline="\n") as f:
    f.write("# Certificate for the strong solution of 4x4 NoGo: the value of every D8 representative of rank 0-7 with |A| >= 9 reachable from the empty board\n")
    f.write("# <rank> <board> -> W <move> : the mover wins (in the child of that move the opponent loses)      <rank> <board> -> L : the mover loses (in every legal child the opponent wins)\n")
    f.write("# board: row 4 (top)/row 3/row 2/row 1 (bottom), each row from column a to d.  B Black, W White, . vacancy.  a1 = column a, row 1.  Even rank = Black to move.\n")
    f.write("# Verify: verify_strong4 certificate.txt\n")
    for _, _, line in rows: f.write(line + "\n")
print("lines", len(rows), "W", sum(1 for r in rows if " W " in r[2]), "L", sum(1 for r in rows if r[2].endswith("L")))
