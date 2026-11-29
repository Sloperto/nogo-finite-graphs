/-
Weak4.R7_11 -- rank 7 T6 단말 55개 (N0771 .. N0825).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0771 : WhiteWins 0x2510 0x0805 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0772 : WhiteWins 0x2031 0x0C04 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0773 : WhiteWins 0x2130 0x0C04 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0774 : WhiteWins 0x3101 0x008C :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0775 : WhiteWins 0x3102 0x008C :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0776 : WhiteWins 0x3110 0x0085 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0777 : WhiteWins 0x3110 0x008C :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0778 : WhiteWins 0x3102 0x0094 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0779 : WhiteWins 0x3120 0x008C :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0780 : WhiteWins 0x3140 0x008C :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0781 : WhiteWins 0x3081 0x010C :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0782 : WhiteWins 0x3082 0x010C :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0783 : WhiteWins 0x3090 0x010C :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0784 : WhiteWins 0x30A0 0x010C :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0785 : WhiteWins 0x30C0 0x010C :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0786 : WhiteWins 0x3300 0x008C :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0787 : WhiteWins 0x3300 0x00C4 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0788 : WhiteWins 0x3280 0x010C :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0789 : WhiteWins 0x3140 0x0284 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0790 : WhiteWins 0x3500 0x00A4 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0791 : WhiteWins 0x3480 0x010C :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0792 : WhiteWins 0x3102 0x0488 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0793 : WhiteWins 0x3801 0x002C :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0794 : WhiteWins 0x3810 0x002C :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0795 : WhiteWins 0x3801 0x0058 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0796 : WhiteWins 0x3802 0x0058 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0797 : WhiteWins 0x3804 0x0058 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0798 : WhiteWins 0x3880 0x010C :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0799 : WhiteWins 0x3880 0x0114 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0800 : WhiteWins 0x3810 0x0184 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0801 : WhiteWins 0x3801 0x0284 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0802 : WhiteWins 0x3011 0x080C :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0803 : WhiteWins 0x3012 0x080C :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0804 : WhiteWins 0x3030 0x080C :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0805 : WhiteWins 0x3050 0x080C :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0806 : WhiteWins 0x3090 0x080C :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0807 : WhiteWins 0x3110 0x0805 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0808 : WhiteWins 0x3110 0x0809 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0809 : WhiteWins 0x3110 0x080C :=
  node_of_t6 (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0810 : WhiteWins 0x3210 0x080C :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0811 : WhiteWins 0x3210 0x0844 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0812 : WhiteWins 0x3410 0x080C :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0813 : WhiteWins 0x3030 0x0C04 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0814 : WhiteWins 0x280C 0x1012 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0815 : WhiteWins 0x2809 0x1014 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0816 : WhiteWins 0x280A 0x1014 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0817 : WhiteWins 0x2805 0x1018 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0818 : WhiteWins 0x2806 0x1018 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0819 : WhiteWins 0x2828 0x1014 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0820 : WhiteWins 0x2824 0x1018 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0821 : WhiteWins 0x2848 0x1014 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0822 : WhiteWins 0x2809 0x1050 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0823 : WhiteWins 0x280A 0x1050 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0824 : WhiteWins 0x2881 0x1014 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0825 : WhiteWins 0x2882 0x1014 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
