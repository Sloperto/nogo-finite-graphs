"""selftest_against_oracle.py — 검증기의 부품을 오라클 값표와 대조하는 자체 점검 (오라클 진단 계측치).

검증기(verify_weak4.py) 실행에는 쓰이지 않는다. 검증기의 T6 구현(Σ8⁺ 상향식 집합 연산)과 T5.2 구현이
옳게 옮겨졌는지를 따로 확인하기 위한 것이다.
  T6  : |A| <= 8 인 4x4 도달 국면 표본에서 t6_mover_loses == (값표가 선수 패)
  T5.2: σ-반대칭 도달 국면에서 t52_mirror_wins 가 참이면 값표도 선수(흑) 패
사용법: python selftest_against_oracle.py [표본 간격, 기본 40]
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
