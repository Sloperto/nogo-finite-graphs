/-
Weak4.R5T -- rank 5 T5.2 단말 12개 (N0101 .. N0210).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
namespace Weak4
open NoGo4

theorem win_N0101 : WhiteWins 0x0901 0x0090 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0102 : WhiteWins 0x0902 0x0090 :=
  node_of_t52 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0123 : WhiteWins 0x1081 0x0108 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0124 : WhiteWins 0x1082 0x0108 :=
  node_of_t52 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0125 : WhiteWins 0x1090 0x0108 :=
  node_of_t52 (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0157 : WhiteWins 0x1801 0x0018 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0158 : WhiteWins 0x1802 0x0018 :=
  node_of_t52 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0159 : WhiteWins 0x1804 0x0018 :=
  node_of_t52 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0173 : WhiteWins 0x1090 0x0808 :=
  node_of_t52 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0198 : WhiteWins 0x2081 0x0104 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0199 : WhiteWins 0x2082 0x0104 :=
  node_of_t52 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem win_N0210 : WhiteWins 0x9002 0x0009 :=
  node_of_t52 (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end Weak4
