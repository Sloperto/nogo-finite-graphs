"""mutation_test.py — verify_strong4 가 틀린 증명서를 실제로 거부하는지 보는 변이 시험.

certificate.txt 를 한 군데씩 고친 사본을 만들어 검증기를 돌리고, 매번 FAIL 이 나오는지 확인한다.
오라클 값표를 쓰지 않는다. 지는 수는 증명서 자체(자식이 W 노드)나 약해결 검증기의 T6 구현으로 고른다.
사용법: python mutation_test.py        (verify_strong4.exe 또는 verify_strong4 가 같은 폴더에 있어야 한다)
"""
import os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "weak4_white_win"))
import verify_weak4 as V                      # 판 표기, 합법수, D8 대표형, (Python) T6 구현만 빌려 쓴다
EXE = next(p for p in (os.path.join(HERE, "verify_strong4.exe"), os.path.join(HERE, "verify_strong4")) if os.path.exists(p))
lines = open(os.path.join(HERE, "certificate.txt"), encoding="utf-8").read().rstrip("\n").split("\n")
body = [i for i, l in enumerate(lines) if l and not l.startswith("#")]
def fields(i):
    t = lines[i].split()
    return int(t[0]), t[1], t[3], (t[4] if len(t) > 4 else None)
cert = {}
for i in body:
    r, b, kind, mv = fields(i); cert[V.parse_board(b)] = (kind, i)

def run(mut, label):
    f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False, encoding="utf-8", newline="\n"); f.write("\n".join(mut) + "\n"); f.close()
    r = subprocess.run([EXE, f.name], capture_output=True, text=True)
    os.unlink(f.name)
    first = next((l for l in r.stdout.split("\n") if l.startswith("ERROR")), "")
    print("%-50s -> %s | %s" % (label, "rejected" if r.returncode == 1 else "ACCEPTED(!)", first[:120]), flush=True)
    return r.returncode == 1
def child(bm, wm, r, p): return (bm | 1 << p, wm) if r % 2 == 0 else (bm, wm | 1 << p)
def line_of(r, bm, wm, tail): return "%d %s -> %s" % (r, V.show(bm, wm), tail)
ok = True
rng = random.Random(4)

# 1. W 수를 지는 합법수로 (자식이 증명서의 W 노드)
for i in body:
    r, b, kind, mv = fields(i)
    if kind == "W" and r <= 5:
        bm, wm = V.parse_board(b)
        alt = next((p for p in V.legal_moves(bm, wm, r % 2) if p != V.unsq(mv) and cert.get(V.canonical(*child(bm, wm, r, p)), ("",))[0] == "W"), None)
        if alt is not None:
            m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(alt)); ok &= run(m, "1  W move -> losing move (child is a W node)"); break
# 2. W 수를 지는 합법수로 (자식이 T6 단말, rank 7)
for i in body:
    r, b, kind, mv = fields(i)
    if kind == "W" and r == 7:
        bm, wm = V.parse_board(b)
        alt = next((p for p in V.legal_moves(bm, wm, 1) if p != V.unsq(mv)
                    and not V.t6_mover_loses(V.signature(bm, wm | 1 << p, 0))), None)
        if alt is not None:
            m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(alt)); ok &= run(m, "2  W move -> losing move (child is a T6 terminal)"); break
# 3. 돌이 있는 칸으로
i = body[3000]; r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
occ = next(p for p in range(16) if (bm | wm) >> p & 1)
m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(occ)); ok &= run(m, "3  W move on an occupied point")
# 4. L 을 W 로 (낮은 rank), 5. L 을 W 로 (rank 7)
for want, label in ((4, "4  L -> W (rank 4 node)"), (7, "5  L -> W (rank 7 node, T6 children)")):
    i = next(i for i in body if fields(i)[0] == want and fields(i)[2] == "L")
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(V.legal_moves(bm, wm, r % 2)[0])); ok &= run(m, label)
# 6. W 를 L 로 (낮은 rank), 7. W 를 L 로 (rank 7)
for want, label in ((3, "6  W -> L (rank 3 node)"), (7, "7  W -> L (rank 7 node)")):
    i = next(i for i in body if fields(i)[0] == want and fields(i)[2] == "W")
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    m = lines[:]; m[i] = line_of(r, bm, wm, "L"); ok &= run(m, label)
# 8. 노드 삭제 (rank 7), 9. 노드 삭제 (rank 3), 10. 루트 삭제
for want, label in ((7, "8  delete a rank 7 node"), (3, "9  delete a rank 3 node"), (0, "10 delete the root line")):
    i = next(i for i in body if fields(i)[0] == want)
    m = lines[:]; del m[i]; ok &= run(m, label)
# 11. 유효하지 않은 판 삽입 (활로 없는 백돌)
ok &= run(lines + ["3 ..../..../B.../WB.. -> L"], "11 insert an invalid board (group without liberty)")
# 12. 돌 균형이 틀린 판 삽입 (흑 3, 백 1)
ok &= run(lines + ["4 ..../..../..B./WB.B -> L"], "12 insert an unbalanced board (3 black, 1 white)")
# 13. D8 대표형이 아닌 상을 삽입
for i in body:
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    img = next(((V.image(p, bm), V.image(p, wm)) for p in V.D8 if (V.image(p, bm), V.image(p, wm)) != (bm, wm)), None)
    if img and r >= 4:
        ok &= run(lines + [line_of(r, img[0], img[1], "L")], "13 insert a non-representative D8 image"); break
# 14. |A| <= 8 인 도달 국면(T6 정의역)을 삽입
while True:
    cells = rng.sample(range(16), 7); bm = sum(1 << p for p in cells[:4]); wm = sum(1 << p for p in cells[4:])
    if not V.valid(bm, wm): continue
    bm, wm = V.canonical(bm, wm)
    if len(set(V.legal_moves(bm, wm, 0)) | set(V.legal_moves(bm, wm, 1))) <= 8: break
ok &= run(lines + [line_of(7, bm, wm, "L")], "14 insert a rank 7 board with |A| <= 8")
# 15. 같은 줄 중복
ok &= run(lines + [lines[body[100]]], "15 duplicate line")
# 16–19. 형식 오류
i = next(i for i in body if fields(i)[2] == "W")
for bad, label in ((lines[i][:-2] + "e5", "16 coordinate e5"), (lines[i][:-1], "17 one-letter coordinate"),
                   (lines[i].replace(" -> W ", " -> X "), "18 unknown tag X"), (lines[i] + " ", "19 trailing blank")):
    m = lines[:]; m[i] = bad; ok &= run(m, label)
# 20. rank 숫자 변조
i = body[5000]; m = lines[:]; m[i] = str((int(lines[i][0]) + 1) % 8) + lines[i][1:]; ok &= run(m, "20 wrong rank digit")
print("all mutations rejected:", ok)
