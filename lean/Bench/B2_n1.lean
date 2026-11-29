-- B2: T5.2 (rot180) 단말 1개
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b2_N0101 : t52MirrorWins 0x0901 0x8090 = true := by decide +kernel
