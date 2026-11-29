-- B2: T5.2 (rot180) 단말 12개 전부
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b2_N0101 : t52MirrorWins 0x0901 0x8090 = true := by decide +kernel
theorem b2_N0102 : t52MirrorWins 0x0902 0x4090 = true := by decide +kernel
theorem b2_N0123 : t52MirrorWins 0x1081 0x8108 = true := by decide +kernel
theorem b2_N0124 : t52MirrorWins 0x1082 0x4108 = true := by decide +kernel
theorem b2_N0125 : t52MirrorWins 0x1090 0x0908 = true := by decide +kernel
theorem b2_N0157 : t52MirrorWins 0x1801 0x8018 = true := by decide +kernel
theorem b2_N0158 : t52MirrorWins 0x1802 0x4018 = true := by decide +kernel
theorem b2_N0159 : t52MirrorWins 0x1804 0x2018 = true := by decide +kernel
theorem b2_N0173 : t52MirrorWins 0x1090 0x0908 = true := by decide +kernel
theorem b2_N0198 : t52MirrorWins 0x2081 0x8104 = true := by decide +kernel
theorem b2_N0199 : t52MirrorWins 0x2082 0x4104 = true := by decide +kernel
theorem b2_N0210 : t52MirrorWins 0x9002 0x4009 = true := by decide +kernel
