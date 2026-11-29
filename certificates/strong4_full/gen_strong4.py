"""gen_strong4.py — 강해결 증명서 생성기 (오라클 사용).

값표(data/values_3pow16.bin)와 D8 대칭류 목록(data/orbits_all.bin)에서, rank 0–7 이고 |A| >= 9 인 모든 D8 대표형에 대해
  선수 승이면   "<rank> <판> -> W <필승수 하나>"
  선수 패이면   "<rank> <판> -> L"
을 적는다. 증명서의 옳고 그름은 verify_strong4.c 가 판정한다. 생성기는 검증 대상이 아니다.
사용법: python gen_strong4.py   ->  certificate.txt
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
    f.write("# NoGo 4x4 강해결 인증 증명서: 빈 판에서 도달 가능한 rank 0-7, |A| >= 9 인 모든 D8 대표형의 값\n")
    f.write("# <rank> <판> -> W <수> : 선수 승 (그 수의 자식에서 상대가 진다)      <rank> <판> -> L : 선수 패 (모든 합법 자식에서 상대가 이긴다)\n")
    f.write("# 판: 4행(위)/3행/2행/1행(아래), 각 행 a열..d열. B 흑, W 백, . 빈점. 좌표 a1 = a열 1행. rank 짝수 = 흑 차례.\n")
    f.write("# 검증: verify_strong4 certificate.txt\n")
    for _, _, line in rows: f.write(line + "\n")
print("lines", len(rows), "W", sum(1 for r in rows if " W " in r[2]), "L", sum(1 for r in rows if r[2].endswith("L")))
