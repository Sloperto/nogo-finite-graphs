/-
Weak4.R7_03 -- rank 7 T6 단말 56개 (N0328 .. N0383).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0328 : WhiteWins 0x08E0 0x0308 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0329 : WhiteWins 0x08E0 0x0310 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0330 : WhiteWins 0x0C82 0x0121 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0331 : WhiteWins 0x0C81 0x0128 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0332 : WhiteWins 0x0C82 0x0128 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0333 : WhiteWins 0x0C90 0x0128 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0334 : WhiteWins 0x0C81 0x0130 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0335 : WhiteWins 0x0C82 0x0130 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0336 : WhiteWins 0x0C84 0x0130 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0337 : WhiteWins 0x0C88 0x0130 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0338 : WhiteWins 0x0CC0 0x0128 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0339 : WhiteWins 0x0CC0 0x0130 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0340 : WhiteWins 0x0F00 0x00B0 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0341 : WhiteWins 0x0E80 0x0128 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0342 : WhiteWins 0x0E80 0x0148 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0343 : WhiteWins 0x0D04 0x0212 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0344 : WhiteWins 0x0D02 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0345 : WhiteWins 0x0D40 0x0290 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0346 : WhiteWins 0x0CC0 0x0308 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0347 : WhiteWins 0x08A2 0x0501 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0348 : WhiteWins 0x08A1 0x0508 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0349 : WhiteWins 0x08A2 0x0508 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0350 : WhiteWins 0x08B0 0x0508 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0351 : WhiteWins 0x08E0 0x0508 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0352 : WhiteWins 0x0AA0 0x0508 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0353 : WhiteWins 0x0093 0x0904 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0354 : WhiteWins 0x00B2 0x0904 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0355 : WhiteWins 0x0294 0x0902 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0356 : WhiteWins 0x0292 0x0904 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0357 : WhiteWins 0x0291 0x0940 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0358 : WhiteWins 0x0292 0x0940 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0359 : WhiteWins 0x0294 0x0940 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0360 : WhiteWins 0x0298 0x0940 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0361 : WhiteWins 0x00D1 0x0B00 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0362 : WhiteWins 0x00D2 0x0B00 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0363 : WhiteWins 0x00D4 0x0B00 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0364 : WhiteWins 0x00D8 0x0B00 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0365 : WhiteWins 0x1142 0x0094 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0366 : WhiteWins 0x108A 0x0141 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0367 : WhiteWins 0x1302 0x0094 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0368 : WhiteWins 0x1301 0x00C8 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0369 : WhiteWins 0x1302 0x00C8 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0370 : WhiteWins 0x1304 0x00C8 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0371 : WhiteWins 0x1310 0x00C8 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0372 : WhiteWins 0x1320 0x00C8 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0373 : WhiteWins 0x1282 0x0141 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0374 : WhiteWins 0x1281 0x0148 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0375 : WhiteWins 0x1282 0x0148 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0376 : WhiteWins 0x12A0 0x0148 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0377 : WhiteWins 0x1142 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0378 : WhiteWins 0x1141 0x0288 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0379 : WhiteWins 0x1142 0x0288 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0380 : WhiteWins 0x1144 0x0288 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0381 : WhiteWins 0x1150 0x0281 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0382 : WhiteWins 0x1150 0x0288 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0383 : WhiteWins 0x1160 0x0288 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
