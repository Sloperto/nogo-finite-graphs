-- B1: T6 단말 1개 (|A| = 8 인 것부터; 백 수 직후의 판, 흑 차례 패)
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b1_N0216 : t6MoverLoses 0x008E 0x2141 true = true := by decide +kernel
