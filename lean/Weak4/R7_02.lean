/-
Weak4.R7_02 -- rank 7 T6 단말 56개 (N0272 .. N0327).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0272 : WhiteWins 0x0132 0x0484 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0273 : WhiteWins 0x0162 0x0484 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0274 : WhiteWins 0x00A6 0x0501 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0275 : WhiteWins 0x00AA 0x0501 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0276 : WhiteWins 0x00E2 0x0501 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0277 : WhiteWins 0x0303 0x0484 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0278 : WhiteWins 0x0312 0x0484 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0279 : WhiteWins 0x0322 0x0484 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0280 : WhiteWins 0x0342 0x0484 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0281 : WhiteWins 0x0321 0x04C0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0282 : WhiteWins 0x0322 0x04C0 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0283 : WhiteWins 0x0324 0x04C0 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0284 : WhiteWins 0x0328 0x04C0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0285 : WhiteWins 0x0330 0x04C0 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0286 : WhiteWins 0x02A2 0x0501 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0287 : WhiteWins 0x02A1 0x0540 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0288 : WhiteWins 0x02A2 0x0540 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0289 : WhiteWins 0x02A4 0x0540 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0290 : WhiteWins 0x02A8 0x0540 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0291 : WhiteWins 0x02B0 0x0540 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0292 : WhiteWins 0x0161 0x0680 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0293 : WhiteWins 0x0162 0x0680 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0294 : WhiteWins 0x0164 0x0680 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0295 : WhiteWins 0x0168 0x0680 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0296 : WhiteWins 0x0170 0x0680 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0297 : WhiteWins 0x00E1 0x0700 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0298 : WhiteWins 0x00E2 0x0700 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0299 : WhiteWins 0x00E4 0x0700 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0300 : WhiteWins 0x00E8 0x0700 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0301 : WhiteWins 0x00F0 0x0700 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0302 : WhiteWins 0x088A 0x0141 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0303 : WhiteWins 0x0B80 0x0058 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0304 : WhiteWins 0x0B04 0x0092 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0305 : WhiteWins 0x0B02 0x0094 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0306 : WhiteWins 0x0B01 0x00D0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0307 : WhiteWins 0x0B02 0x00D0 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0308 : WhiteWins 0x0B04 0x00D0 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0309 : WhiteWins 0x0B08 0x00D0 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0310 : WhiteWins 0x0B20 0x00D0 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0311 : WhiteWins 0x0A82 0x0141 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0312 : WhiteWins 0x0A81 0x0148 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0313 : WhiteWins 0x0A82 0x0148 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0314 : WhiteWins 0x0A90 0x0148 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0315 : WhiteWins 0x0AA0 0x0148 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0316 : WhiteWins 0x0944 0x0212 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0317 : WhiteWins 0x0950 0x0281 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0318 : WhiteWins 0x0941 0x0290 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0319 : WhiteWins 0x0942 0x0290 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0320 : WhiteWins 0x0960 0x0290 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0321 : WhiteWins 0x08C2 0x0301 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0322 : WhiteWins 0x08C1 0x0308 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0323 : WhiteWins 0x08D0 0x0308 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0324 : WhiteWins 0x08C1 0x0310 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0325 : WhiteWins 0x08C2 0x0310 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0326 : WhiteWins 0x08C4 0x0310 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0327 : WhiteWins 0x08C8 0x0310 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
