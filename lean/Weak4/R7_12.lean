/-
Weak4.R7_12 -- rank 7 T6 단말 55개 (N0826 .. N0880).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0826 : WhiteWins 0x2888 0x1014 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0827 : WhiteWins 0x28A0 0x1014 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0828 : WhiteWins 0x28C0 0x1014 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0829 : WhiteWins 0x2888 0x1104 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0830 : WhiteWins 0x2A08 0x1014 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0831 : WhiteWins 0x2A04 0x1018 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0832 : WhiteWins 0x2A80 0x1014 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0833 : WhiteWins 0x2C08 0x1014 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0834 : WhiteWins 0x2C04 0x1018 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0835 : WhiteWins 0x2C80 0x1014 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0836 : WhiteWins 0x2015 0x1808 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0837 : WhiteWins 0x2016 0x1808 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0838 : WhiteWins 0x0305 0x20C0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0839 : WhiteWins 0x0505 0x20A0 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0840 : WhiteWins 0x0125 0x2480 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0841 : WhiteWins 0x0807 0x2018 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0842 : WhiteWins 0x0826 0x2018 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0843 : WhiteWins 0x0906 0x2009 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0844 : WhiteWins 0x0906 0x2018 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0845 : WhiteWins 0x081C 0x2102 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0846 : WhiteWins 0x0816 0x2108 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0847 : WhiteWins 0x0886 0x2101 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0848 : WhiteWins 0x0894 0x2102 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0849 : WhiteWins 0x0815 0x2180 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0850 : WhiteWins 0x0816 0x2180 :=
  node_of_t6 (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0851 : WhiteWins 0x0A06 0x2018 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0852 : WhiteWins 0x0C06 0x2018 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0853 : WhiteWins 0x011C 0x2801 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0854 : WhiteWins 0x0115 0x2808 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0855 : WhiteWins 0x0116 0x2808 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0856 : WhiteWins 0x0194 0x2801 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0857 : WhiteWins 0x0115 0x2880 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0858 : WhiteWins 0x0116 0x2880 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0859 : WhiteWins 0x1105 0x2088 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0860 : WhiteWins 0x1806 0x2018 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0861 : WhiteWins 0x1015 0x2808 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0862 : WhiteWins 0x1016 0x2808 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0863 : WhiteWins 0x080D 0x3010 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0864 : WhiteWins 0x080E 0x3010 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0865 : WhiteWins 0x5804 0x001A :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0866 : WhiteWins 0x5820 0x001A :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0867 : WhiteWins 0x5840 0x001A :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0868 : WhiteWins 0x5880 0x001A :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0869 : WhiteWins 0x5804 0x0092 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0870 : WhiteWins 0x5900 0x001A :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0871 : WhiteWins 0x5A00 0x001A :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0872 : WhiteWins 0x5C00 0x001A :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0873 : WhiteWins 0x5011 0x080A :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0874 : WhiteWins 0x5014 0x080A :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0875 : WhiteWins 0x5030 0x080A :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0876 : WhiteWins 0x5050 0x080A :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0877 : WhiteWins 0x5110 0x0809 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0878 : WhiteWins 0x5110 0x080A :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0879 : WhiteWins 0x5210 0x080A :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0880 : WhiteWins 0x4888 0x1012 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
