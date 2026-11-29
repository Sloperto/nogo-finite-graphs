/-
Weak4.R7_13 -- rank 7 T6 단말 55개 (N0881 .. N0935).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0881 : WhiteWins 0x4118 0x1801 :=
  node_of_t6 (v := 1) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0882 : WhiteWins 0x6801 0x1084 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0883 : WhiteWins 0x4089 0x2900 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0884 : WhiteWins 0x1013 0x4808 :=
  node_of_t6 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0885 : WhiteWins 0x008B 0x5800 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0886 : WhiteWins 0x9102 0x0089 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0887 : WhiteWins 0x9104 0x0089 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0888 : WhiteWins 0x9110 0x0089 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0889 : WhiteWins 0x9120 0x0089 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0890 : WhiteWins 0x9140 0x0089 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0891 : WhiteWins 0x9082 0x0109 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0892 : WhiteWins 0x9090 0x0109 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0893 : WhiteWins 0x90A0 0x0109 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0894 : WhiteWins 0x90C0 0x0109 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0895 : WhiteWins 0x9202 0x0049 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0896 : WhiteWins 0x9204 0x0049 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0897 : WhiteWins 0x9210 0x0049 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0898 : WhiteWins 0x9220 0x0049 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0899 : WhiteWins 0x9280 0x0049 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0900 : WhiteWins 0x9300 0x0049 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0901 : WhiteWins 0x9300 0x0089 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0902 : WhiteWins 0x9280 0x0109 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0903 : WhiteWins 0x9042 0x0209 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0904 : WhiteWins 0x9044 0x0209 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0905 : WhiteWins 0x9050 0x0209 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0906 : WhiteWins 0x9060 0x0209 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0907 : WhiteWins 0x90C0 0x0209 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0908 : WhiteWins 0x9140 0x0209 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0909 : WhiteWins 0x9500 0x0029 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0910 : WhiteWins 0x9500 0x0089 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0911 : WhiteWins 0x9480 0x0109 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0912 : WhiteWins 0x9600 0x0029 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0913 : WhiteWins 0x9440 0x0209 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0914 : WhiteWins 0x9120 0x0409 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0915 : WhiteWins 0x9900 0x0019 :=
  node_of_t6 (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0916 : WhiteWins 0x9880 0x0109 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0917 : WhiteWins 0x8118 0x1081 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0918 : WhiteWins 0x808A 0x1101 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0919 : WhiteWins 0x808C 0x1101 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0920 : WhiteWins 0x8098 0x1101 :=
  node_of_t6 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0921 : WhiteWins 0x80A8 0x1101 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0922 : WhiteWins 0x80C8 0x1101 :=
  node_of_t6 (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0923 : WhiteWins 0x8288 0x1041 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0924 : WhiteWins 0x8288 0x1101 :=
  node_of_t6 (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0925 : WhiteWins 0x80C8 0x1201 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0926 : WhiteWins 0x8488 0x1021 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0927 : WhiteWins 0x8488 0x1101 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0928 : WhiteWins 0x80A8 0x1401 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0929 : WhiteWins 0x880A 0x1011 :=
  node_of_t6 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0930 : WhiteWins 0x880C 0x1011 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0931 : WhiteWins 0x8888 0x1011 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0932 : WhiteWins 0xB100 0x0089 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0933 : WhiteWins 0xB080 0x0109 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0934 : WhiteWins 0xB800 0x0019 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0935 : WhiteWins 0xB010 0x0809 :=
  node_of_t6 (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
