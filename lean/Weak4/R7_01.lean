/-
Weak4.R7_01 -- rank 7 T6 단말 56개 (N0216 .. N0271).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0216 : WhiteWins 0x008E 0x0141 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0217 : WhiteWins 0x00AA 0x0141 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0218 : WhiteWins 0x0286 0x0141 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0219 : WhiteWins 0x028A 0x0141 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0220 : WhiteWins 0x02A2 0x0141 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0221 : WhiteWins 0x0143 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0222 : WhiteWins 0x0154 0x0281 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0223 : WhiteWins 0x0152 0x0284 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0224 : WhiteWins 0x0158 0x0281 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0225 : WhiteWins 0x0162 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0226 : WhiteWins 0x0170 0x0281 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0227 : WhiteWins 0x00C6 0x0301 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0228 : WhiteWins 0x00CA 0x0301 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0229 : WhiteWins 0x00E2 0x0301 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0230 : WhiteWins 0x0514 0x00A1 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0231 : WhiteWins 0x0518 0x00A1 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0232 : WhiteWins 0x0503 0x00B0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0233 : WhiteWins 0x0506 0x00B0 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0234 : WhiteWins 0x050A 0x00B0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0235 : WhiteWins 0x0550 0x00A1 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0236 : WhiteWins 0x0542 0x00B0 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0237 : WhiteWins 0x0486 0x0121 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0238 : WhiteWins 0x048A 0x0121 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0239 : WhiteWins 0x04C2 0x0121 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0240 : WhiteWins 0x048A 0x0141 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0241 : WhiteWins 0x0710 0x00A1 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0242 : WhiteWins 0x0702 0x00B0 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0243 : WhiteWins 0x0701 0x00E0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0244 : WhiteWins 0x0702 0x00E0 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0245 : WhiteWins 0x0704 0x00E0 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0246 : WhiteWins 0x0708 0x00E0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0247 : WhiteWins 0x0710 0x00E0 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0248 : WhiteWins 0x0682 0x0121 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0249 : WhiteWins 0x0682 0x0141 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0250 : WhiteWins 0x0681 0x0160 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0251 : WhiteWins 0x0682 0x0160 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0252 : WhiteWins 0x0684 0x0160 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0253 : WhiteWins 0x0688 0x0160 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0254 : WhiteWins 0x0690 0x0160 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0255 : WhiteWins 0x0503 0x0284 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0256 : WhiteWins 0x0512 0x0284 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0257 : WhiteWins 0x0522 0x0284 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0258 : WhiteWins 0x0542 0x0284 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0259 : WhiteWins 0x0550 0x0281 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0260 : WhiteWins 0x0541 0x02A0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0261 : WhiteWins 0x0542 0x02A0 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0262 : WhiteWins 0x0544 0x02A0 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0263 : WhiteWins 0x0548 0x02A0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0264 : WhiteWins 0x0550 0x02A0 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0265 : WhiteWins 0x04C2 0x0301 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0266 : WhiteWins 0x04C1 0x0320 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0267 : WhiteWins 0x04C2 0x0320 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0268 : WhiteWins 0x04C4 0x0320 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0269 : WhiteWins 0x04C8 0x0320 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0270 : WhiteWins 0x04D0 0x0320 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0271 : WhiteWins 0x0123 0x0484 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
