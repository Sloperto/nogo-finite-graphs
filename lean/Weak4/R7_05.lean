/-
Weak4.R7_05 -- rank 7 T6 단말 56개 (N0440 .. N0495).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0440 : WhiteWins 0x1230 0x0448 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0441 : WhiteWins 0x1320 0x0448 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0442 : WhiteWins 0x1302 0x0484 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0443 : WhiteWins 0x1302 0x0488 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0444 : WhiteWins 0x1320 0x0488 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0445 : WhiteWins 0x1282 0x0501 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0446 : WhiteWins 0x12A0 0x0508 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0447 : WhiteWins 0x1061 0x0608 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0448 : WhiteWins 0x1062 0x0608 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0449 : WhiteWins 0x1070 0x0608 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0450 : WhiteWins 0x1160 0x0608 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0451 : WhiteWins 0x1904 0x0092 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0452 : WhiteWins 0x1902 0x0094 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0453 : WhiteWins 0x1901 0x0098 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0454 : WhiteWins 0x1902 0x0098 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0455 : WhiteWins 0x1904 0x0098 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0456 : WhiteWins 0x1920 0x0098 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0457 : WhiteWins 0x1940 0x0098 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0458 : WhiteWins 0x1881 0x0118 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0459 : WhiteWins 0x1882 0x0118 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0460 : WhiteWins 0x18A0 0x0118 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0461 : WhiteWins 0x18C0 0x0118 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0462 : WhiteWins 0x1A01 0x0058 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0463 : WhiteWins 0x1A02 0x0058 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0464 : WhiteWins 0x1A04 0x0058 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0465 : WhiteWins 0x1A20 0x0058 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0466 : WhiteWins 0x1A80 0x0058 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0467 : WhiteWins 0x1A04 0x00D0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0468 : WhiteWins 0x1B00 0x0058 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0469 : WhiteWins 0x1B00 0x0098 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0470 : WhiteWins 0x1B00 0x00C8 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0471 : WhiteWins 0x1A80 0x0118 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0472 : WhiteWins 0x1A80 0x0148 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0473 : WhiteWins 0x1844 0x0212 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0474 : WhiteWins 0x1841 0x0218 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0475 : WhiteWins 0x1842 0x0218 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0476 : WhiteWins 0x1860 0x0218 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0477 : WhiteWins 0x18C0 0x0218 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0478 : WhiteWins 0x1940 0x0218 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0479 : WhiteWins 0x1940 0x0288 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0480 : WhiteWins 0x18C0 0x0308 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0481 : WhiteWins 0x1C01 0x0038 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0482 : WhiteWins 0x1C02 0x0038 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0483 : WhiteWins 0x1C04 0x0038 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0484 : WhiteWins 0x1C40 0x0038 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0485 : WhiteWins 0x1C80 0x0038 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0486 : WhiteWins 0x1D00 0x0038 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0487 : WhiteWins 0x1D00 0x0098 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0488 : WhiteWins 0x1D00 0x00A8 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0489 : WhiteWins 0x1C80 0x0118 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0490 : WhiteWins 0x1C80 0x0128 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0491 : WhiteWins 0x1E00 0x0038 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0492 : WhiteWins 0x1E00 0x0058 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0493 : WhiteWins 0x1C04 0x0212 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0494 : WhiteWins 0x1C40 0x0218 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0495 : WhiteWins 0x180C 0x0412 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
