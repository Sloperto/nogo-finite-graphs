"""mutation_test.py — 검증기가 틀린 증명서를 실제로 거부하는지 보는 변이 시험.

certificate.txt 를 한 군데씩 고친 사본을 만들어 verify_weak4.py 를 돌리고, 매번 "실패"가 나오는지 확인한다.
오라클을 쓰지 않는다 (지는 수는 검증기의 T6 판정으로 고른다).
사용법: python mutation_test.py
"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import verify_weak4 as V
lines = open(os.path.join(HERE, "certificate.txt"), encoding="utf-8").read().split("\n")
body = [i for i, l in enumerate(lines) if l and not l.startswith("#")]
def fields(i):
    head, tail = lines[i].split("|"); name, rk, board, _, mv = head.split()
    return name, int(rk[1:]), board, mv, tail.split()
def run(mut, label):
    f = tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False, encoding="utf-8"); f.write("\n".join(mut)); f.close()
    r = subprocess.run([sys.executable, os.path.join(HERE, "verify_weak4.py"), f.name], capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=dict(os.environ, PYTHONIOENCODING="utf-8"))
    os.unlink(f.name)
    first = next((l for l in r.stdout.split("\n") if l.startswith("오류")), "")
    print("%-44s -> %s | %s" % (label, "거부됨" if r.returncode == 1 else "통과함(!)", first[:110]))
    return r.returncode == 1
ok = True
# 1. rank 7 노드의 백 수를 지는 합법수로 바꿈
for i in body:
    name, r, board, mv, tail = fields(i)
    if r == 7 and tail == ["T6"]:
        bm, wm = V.parse_board(board)
        alt = next((p for p in V.legal_moves(bm, wm, 1) if p != V.unsq(mv)
                    and not V.t6_mover_loses(V.signature(bm, wm | 1 << p, 0))), None)
        if alt is not None:
            m = lines[:]; m[i] = lines[i].replace("-> " + mv, "-> " + V.sq(alt)); ok &= run(m, "1 지는 백 수로 교체 (" + name + ")"); break
# 2. 불법인 백 수
name, r, board, mv, tail = fields(body[5]); bm, wm = V.parse_board(board)
bad = next(p for p in range(16) if (bm | wm) >> p & 1)
m = lines[:]; m[body[5]] = lines[body[5]].replace("-> " + mv, "-> " + V.sq(bad)); ok &= run(m, "2 돌이 있는 칸에 백 수 (" + name + ")")
# 3. 노드 한 줄 삭제
m = lines[:]; del m[body[400]]; ok &= run(m, "3 노드 한 줄 삭제")
# 4. 흑 응수 하나를 목록에서 뺌
i = next(i for i in body if len(fields(i)[4]) > 3)
name, r, board, mv, tail = fields(i)
m = lines[:]; m[i] = lines[i].replace(" " + tail[1], "", 1); ok &= run(m, "4 흑 응수 하나 누락 (" + name + ")")
# 5. 응수의 대상을 다른 노드로 바꿈
tgt = next(t for t in tail if ">N" in t); other = "N0900" if not tgt.endswith("N0900") else "N0901"
m = lines[:]; m[i] = lines[i].replace(tgt, tgt.split(">")[0] + ">" + other, 1); ok &= run(m, "5 응수 대상 바꿔치기 (" + name + ")")
# 6. 전개 노드를 통째로 T6 단말이라 주장
m = lines[:]; m[i] = lines[i].split("|")[0] + "| T6"; ok &= run(m, "6 |A| > 8 인 판을 T6 단말로 주장 (" + name + ")")
# 7. 노드로 가는 응수를 T6 단말이라 주장
m = lines[:]; m[i] = lines[i].replace(tgt, tgt.split(">")[0] + ">T6", 1); ok &= run(m, "7 응수 뒤를 T6 단말로 주장 (" + name + ")")
# 8. T5.2 단말이 아닌 판을 T5.2 라 주장
m = lines[:]; m[i] = lines[i].split("|")[0] + "| T5.2:rot180"; ok &= run(m, "8 T5.2 단말로 주장 (" + name + ")")
# 9. rank 1 노드 삭제 (루트 망라성)
m = lines[:]; del m[body[0]]; ok &= run(m, "9 rank 1 노드 삭제")
# 10. rank 표기 변조
m = lines[:]; m[body[40]] = lines[body[40]].replace(" r5 ", " r3 ", 1) if " r5 " in lines[body[40]] else lines[body[40]].replace(" r3 ", " r5 ", 1); ok &= run(m, "10 rank 표기 변조")
print("모든 변이 거부:", ok)
