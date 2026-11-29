"""gen_weak4.py — 약해결 증명서 생성기 (오라클 사용).

생성기는 tools/ 의 오라클 값표와 R05 의 「180° 흉내 + 1-swap 재짝짓기」 전략 탐색을 써서 백의 수를 고른다.
증명서의 옳고 그름은 생성기가 아니라 verify_weak4.py 가 판정한다. 생성기는 검증 대상이 아니다.

절차
  1. tools/r05_kernel_mirror.run("H8", "repair") 로 백 전략을 얻고, D8 국면마다 처음 나온 결정 하나만 남긴다
     (결정이 국면만의 함수가 되도록).
  2. 빈 판에서 그 결정을 따라 닫힘을 구한다. 백 수 직후의 판이 |A| <= 8 이면 T6, σ-반대칭이고 순수 흉내가
     이기면 T5.2 단말로 적고, 아니면 흑의 모든 합법 응수를 적는다 (응수 뒤 |A| <= 8 이면 T6, 아니면 다음 노드).
사용법: python gen_weak4.py   ->  certificate.txt
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_weak4 as V
os.chdir(os.path.join(HERE, "..", "..", "tools")); sys.path.insert(0, os.getcwd()); sys.argv = sys.argv[:1]
import r05_kernel_mirror as KM
import mirror_depth as M


def canon_with_move(bm, wm, v=None):
    best = None
    for perm in V.D8:
        b, w = V.image(perm, bm), V.image(perm, wm)
        code = sum(3 ** p for p in V.bits(b)) + sum(2 * 3 ** p for p in V.bits(w))
        if best is None or code < best[0]: best = (code, b, w, perm[v] if v is not None else None)
    return best


def active(bm, wm):
    return len(set(V.legal_moves(bm, wm, 0)) | set(V.legal_moves(bm, wm, 1)))


col = []
summary = KM.run("H8", "repair", col)
dec = {}
for bm, wm, v in col:
    c, b, w, v2 = canon_with_move(bm, wm, v)
    dec.setdefault((b, w), v2)

nodes, queue, fallback = {}, [], 0
for q in V.legal_moves(0, 0, 0):
    queue.append(V.canonical(1 << q, 0))
while queue:
    key = queue.pop()
    if key in nodes: continue
    bm, wm = key
    v = dec.get(key)
    if v is None:                                   # 전략 탐색이 다른 이력에서만 지나간 국면: 오라클로 필승수 선택
        fallback += 1
        v = min(p for p in V.legal_moves(bm, wm, 1) if M.val(bm, wm | 1 << p) == 2)
    qb, qw = bm, wm | 1 << v
    if active(qb, qw) <= 8:
        nodes[key] = (v, "T6"); continue
    t52 = next((n for n in V.SIGMAS if V.t52_mirror_wins(qb, qw, n)), None)
    if t52:
        nodes[key] = (v, "T5.2:" + t52); continue
    reps = []
    for q in V.legal_moves(qb, qw, 0):
        cb, cw = qb | 1 << q, qw
        if active(cb, cw) <= 8: reps.append((q, "T6"))
        else:
            ck = V.canonical(cb, cw); reps.append((q, ck)); queue.append(ck)
    nodes[key] = (v, reps)

order = sorted(nodes, key=lambda k: (V.popcount(k[0] | k[1]), sum(3 ** p for p in V.bits(k[0])) + sum(2 * 3 ** p for p in V.bits(k[1]))))
name = {k: "N%04d" % (i + 1) for i, k in enumerate(order)}
out = open(os.path.join(HERE, "certificate.txt"), "w", encoding="utf-8", newline="\n")
out.write("""# NoGo 4x4 약해결 인증 증명서 — 빈 판은 백(나중 쪽) 필승
# 줄 하나 = 백 결정 노드 하나:   이름 rank 판 -> 백의 수 | 그 뒤
#   판: 4행(위)/3행/2행/1행(아래), 각 행은 a열..d열.  B 흑, W 백, . 빈점.  좌표 a1 = a열 1행.  판은 D8 대표형.
#   "| T6"          : 백의 수 직후의 판이 T6 단말 (|A| <= 8, 흑 차례 패)
#   "| T5.2:<σ>"    : 백의 수 직후의 판이 T5.2 단말 (σ-반대칭, 흉내 도달 집합에 흉내 단수 없음)
#   "| a1>N0007 …"  : 백의 수 뒤 흑의 모든 합법 응수와 그 대상 (다음 백 결정 노드, 또는 T6 = 응수 뒤 판이 |A| <= 8 이고 백 차례 승)
# 루트: 빈 판에서 흑의 모든 합법 첫수는 rank 1 노드로 간다.
# 검증: python verify_weak4.py certificate.txt
""")
for k in order:
    v, tail = nodes[k]
    t = tail if isinstance(tail, str) else " ".join("%s>%s" % (V.sq(q), tg if tg == "T6" else name[tg]) for q, tg in tail)
    out.write("%s r%d %s -> %s | %s\n" % (name[k], V.popcount(k[0] | k[1]), V.show(*k), V.sq(v), t))
out.close()
print("R05 strategy summary:", summary)
print("certificate nodes:", len(nodes), "fallback decisions:", fallback)
