-- B0: 기준선 (라이브러리 불러오기 + 자명한 정리 하나)
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b0 : nz 1 = true := by decide +kernel
