-- B1: T6 단말 50개 (|A| = 8 인 것부터; 백 수 직후의 판, 흑 차례 패)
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
theorem b1_N0226 : t6MoverLoses 0x0170 0x0681 true = true := by decide +kernel
theorem b1_N0227 : t6MoverLoses 0x00C6 0x2301 true = true := by decide +kernel
theorem b1_N0228 : t6MoverLoses 0x00CA 0x0321 true = true := by decide +kernel
theorem b1_N0229 : t6MoverLoses 0x00E2 0x0701 true = true := by decide +kernel
theorem b1_N0230 : t6MoverLoses 0x0514 0x20A1 true = true := by decide +kernel
theorem b1_N0231 : t6MoverLoses 0x0518 0x10A1 true = true := by decide +kernel
theorem b1_N0232 : t6MoverLoses 0x0503 0x10B0 true = true := by decide +kernel
theorem b1_N0233 : t6MoverLoses 0x0506 0x20B0 true = true := by decide +kernel
theorem b1_N0234 : t6MoverLoses 0x050A 0x10B0 true = true := by decide +kernel
theorem b1_N0235 : t6MoverLoses 0x0550 0x02A1 true = true := by decide +kernel
theorem b1_N0236 : t6MoverLoses 0x0542 0x40B0 true = true := by decide +kernel
theorem b1_N0237 : t6MoverLoses 0x0486 0x2121 true = true := by decide +kernel
theorem b1_N0238 : t6MoverLoses 0x048A 0x0921 true = true := by decide +kernel
theorem b1_N0239 : t6MoverLoses 0x04C2 0x0321 true = true := by decide +kernel
theorem b1_N0240 : t6MoverLoses 0x048A 0x0161 true = true := by decide +kernel
theorem b1_N0241 : t6MoverLoses 0x0710 0x00E1 true = true := by decide +kernel
theorem b1_N0242 : t6MoverLoses 0x0702 0x00F0 true = true := by decide +kernel
theorem b1_N0243 : t6MoverLoses 0x0701 0x80E0 true = true := by decide +kernel
theorem b1_N0244 : t6MoverLoses 0x0702 0x40E0 true = true := by decide +kernel
theorem b1_N0245 : t6MoverLoses 0x0704 0x20E0 true = true := by decide +kernel
theorem b1_N0246 : t6MoverLoses 0x0708 0x10E0 true = true := by decide +kernel
theorem b1_N0247 : t6MoverLoses 0x0710 0x08E0 true = true := by decide +kernel
theorem b1_N0248 : t6MoverLoses 0x0682 0x0161 true = true := by decide +kernel
theorem b1_N0250 : t6MoverLoses 0x0681 0x8160 true = true := by decide +kernel
theorem b1_N0251 : t6MoverLoses 0x0682 0x4160 true = true := by decide +kernel
theorem b1_N0252 : t6MoverLoses 0x0684 0x2160 true = true := by decide +kernel
theorem b1_N0253 : t6MoverLoses 0x0688 0x1160 true = true := by decide +kernel
theorem b1_N0254 : t6MoverLoses 0x0690 0x0960 true = true := by decide +kernel
theorem b1_N0255 : t6MoverLoses 0x0503 0x8284 true = true := by decide +kernel
theorem b1_N0256 : t6MoverLoses 0x0512 0x1284 true = true := by decide +kernel
theorem b1_N0257 : t6MoverLoses 0x0522 0x02C4 true = true := by decide +kernel
theorem b1_N0258 : t6MoverLoses 0x0542 0x02A4 true = true := by decide +kernel
theorem b1_N0260 : t6MoverLoses 0x0541 0x82A0 true = true := by decide +kernel
theorem b1_N0261 : t6MoverLoses 0x0542 0x42A0 true = true := by decide +kernel
theorem b1_N0262 : t6MoverLoses 0x0544 0x22A0 true = true := by decide +kernel
theorem b1_N0263 : t6MoverLoses 0x0548 0x12A0 true = true := by decide +kernel
theorem b1_N0264 : t6MoverLoses 0x0550 0x0AA0 true = true := by decide +kernel
theorem b1_N0266 : t6MoverLoses 0x04C1 0x8320 true = true := by decide +kernel
theorem b1_N0267 : t6MoverLoses 0x04C2 0x4320 true = true := by decide +kernel
theorem b1_N0268 : t6MoverLoses 0x04C4 0x2320 true = true := by decide +kernel
