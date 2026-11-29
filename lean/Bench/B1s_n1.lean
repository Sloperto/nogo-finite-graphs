-- B1 비교: 스칼라 표현(패턴을 하나씩 순회)으로 T6 단말 1개
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b1s_N0216 : t6MoverLosesS 0x008E 0x2141 true = true := by decide +kernel
