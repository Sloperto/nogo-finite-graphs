-- B1: T6 단말 10개 (|A| = 8 인 것부터; 백 수 직후의 판, 흑 차례 패)
-- gen_bench.py 가 만든 파일. 손으로 고치지 않는다.
import NoGoBench
open NoGo

theorem b1_N0216 : t6MoverLoses 0x008E 0x2141 true = true := by decide +kernel
theorem b1_N0217 : t6MoverLoses 0x00AA 0x0541 true = true := by decide +kernel
theorem b1_N0218 : t6MoverLoses 0x0286 0x2141 true = true := by decide +kernel
theorem b1_N0219 : t6MoverLoses 0x028A 0x1141 true = true := by decide +kernel
theorem b1_N0220 : t6MoverLoses 0x02A2 0x0541 true = true := by decide +kernel
theorem b1_N0221 : t6MoverLoses 0x0143 0x0684 true = true := by decide +kernel
theorem b1_N0222 : t6MoverLoses 0x0154 0x2281 true = true := by decide +kernel
theorem b1_N0223 : t6MoverLoses 0x0152 0x1284 true = true := by decide +kernel
theorem b1_N0224 : t6MoverLoses 0x0158 0x1281 true = true := by decide +kernel
theorem b1_N0225 : t6MoverLoses 0x0162 0x0684 true = true := by decide +kernel
