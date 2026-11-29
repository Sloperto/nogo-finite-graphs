/-
Weak4.R7_08 -- rank 7 T6 단말 55개 (N0606 .. N0660).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0606 : WhiteWins 0x0911 0x1088 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0607 : WhiteWins 0x0912 0x1088 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0608 : WhiteWins 0x0914 0x1088 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0609 : WhiteWins 0x0930 0x1088 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0610 : WhiteWins 0x0950 0x1088 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0611 : WhiteWins 0x0891 0x1108 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0612 : WhiteWins 0x0892 0x1108 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0613 : WhiteWins 0x0889 0x1110 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0614 : WhiteWins 0x088A 0x1110 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0615 : WhiteWins 0x088C 0x1110 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0616 : WhiteWins 0x08B0 0x1108 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0617 : WhiteWins 0x08D0 0x1108 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0618 : WhiteWins 0x0A0C 0x1012 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0619 : WhiteWins 0x0A09 0x1050 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0620 : WhiteWins 0x0A0A 0x1050 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0621 : WhiteWins 0x0A0C 0x1050 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0622 : WhiteWins 0x0849 0x1210 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0623 : WhiteWins 0x084A 0x1210 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0624 : WhiteWins 0x084C 0x1210 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0625 : WhiteWins 0x0C0C 0x1012 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0626 : WhiteWins 0x0C09 0x1030 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0627 : WhiteWins 0x0C0A 0x1030 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0628 : WhiteWins 0x0C0C 0x1030 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0629 : WhiteWins 0x0829 0x1410 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0630 : WhiteWins 0x082A 0x1410 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0631 : WhiteWins 0x082C 0x1410 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0632 : WhiteWins 0x011C 0x1801 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0633 : WhiteWins 0x0138 0x1801 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0634 : WhiteWins 0x0158 0x1801 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0635 : WhiteWins 0x0198 0x1801 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0636 : WhiteWins 0x0119 0x1880 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0637 : WhiteWins 0x011A 0x1880 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0638 : WhiteWins 0x011C 0x1880 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0639 : WhiteWins 0x0099 0x1900 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0640 : WhiteWins 0x009A 0x1900 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0641 : WhiteWins 0x009C 0x1900 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0642 : WhiteWins 0x0219 0x1840 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0643 : WhiteWins 0x021A 0x1840 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0644 : WhiteWins 0x021C 0x1840 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0645 : WhiteWins 0x0318 0x1801 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0646 : WhiteWins 0x001D 0x1A00 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0647 : WhiteWins 0x001E 0x1A00 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0648 : WhiteWins 0x003C 0x1A00 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0649 : WhiteWins 0x0059 0x1A00 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0650 : WhiteWins 0x005A 0x1A00 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0651 : WhiteWins 0x005C 0x1A00 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0652 : WhiteWins 0x009C 0x1A00 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0653 : WhiteWins 0x011C 0x1A00 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0654 : WhiteWins 0x0152 0x1A00 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0655 : WhiteWins 0x0154 0x1A00 :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0656 : WhiteWins 0x0419 0x1820 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0657 : WhiteWins 0x041A 0x1820 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0658 : WhiteWins 0x041C 0x1820 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0659 : WhiteWins 0x0518 0x1801 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0660 : WhiteWins 0x0512 0x1820 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
