/-
Weak4.Main -- rank 1 전개 노드와 루트 3개 (N0001 .. N0003).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
import Weak4.R3
namespace Weak4
open NoGo4

theorem win_N0001 : WhiteWins 0x0001 0x0000 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1100) (tw := 0x0008) (by decide +kernel) win_N0032)
      (edge_of_node (tb := 0x1010) (tw := 0x0008) (by decide +kernel) win_N0029)
      (edge_of_node (tb := 0x1001) (tw := 0x0008) (by decide +kernel) win_N0026)
      (edge_of_node (tb := 0x1100) (tw := 0x0008) (by decide +kernel) win_N0032)
      (edge_of_node (tb := 0x1200) (tw := 0x0008) (by decide +kernel) win_N0033)
      (edge_of_node (tb := 0x1020) (tw := 0x0008) (by decide +kernel) win_N0030)
      (edge_of_node (tb := 0x1002) (tw := 0x0008) (by decide +kernel) win_N0027)
      (edge_of_node (tb := 0x1010) (tw := 0x0008) (by decide +kernel) win_N0029)
      (edge_of_node (tb := 0x1020) (tw := 0x0008) (by decide +kernel) win_N0030)
      (edge_of_node (tb := 0x1040) (tw := 0x0008) (by decide +kernel) win_N0031)
      (edge_of_node (tb := 0x1004) (tw := 0x0008) (by decide +kernel) win_N0028)
      (edge_of_node (tb := 0x1001) (tw := 0x0008) (by decide +kernel) win_N0026)
      (edge_of_node (tb := 0x1002) (tw := 0x0008) (by decide +kernel) win_N0027)
      (edge_of_node (tb := 0x1004) (tw := 0x0008) (by decide +kernel) win_N0028)
      (edge_illegal (by decide +kernel)))

theorem win_N0002 : WhiteWins 0x0002 0x0000 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0088) (tw := 0x0100) (by decide +kernel) win_N0014)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0110) (tw := 0x0080) (by decide +kernel) win_N0008)
      (edge_of_node (tb := 0x0101) (tw := 0x0080) (by decide +kernel) win_N0004)
      (edge_of_node (tb := 0x0084) (tw := 0x0100) (by decide +kernel) win_N0013)
      (edge_of_node (tb := 0x00C0) (tw := 0x0100) (by decide +kernel) win_N0017)
      (edge_of_node (tb := 0x0120) (tw := 0x0080) (by decide +kernel) win_N0009)
      (edge_of_node (tb := 0x0102) (tw := 0x0080) (by decide +kernel) win_N0005)
      (edge_of_node (tb := 0x0082) (tw := 0x0100) (by decide +kernel) win_N0012)
      (edge_of_node (tb := 0x00A0) (tw := 0x0100) (by decide +kernel) win_N0016)
      (edge_of_node (tb := 0x0140) (tw := 0x0080) (by decide +kernel) win_N0010)
      (edge_of_node (tb := 0x0104) (tw := 0x0080) (by decide +kernel) win_N0006)
      (edge_of_node (tb := 0x0081) (tw := 0x0100) (by decide +kernel) win_N0011)
      (edge_of_node (tb := 0x0090) (tw := 0x0100) (by decide +kernel) win_N0015)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0108) (tw := 0x0080) (by decide +kernel) win_N0007))

theorem win_N0003 : WhiteWins 0x0020 0x0000 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0048) (tw := 0x0200) (by decide +kernel) win_N0025)
      (edge_of_node (tb := 0x0300) (tw := 0x0040) (by decide +kernel) win_N0024)
      (edge_of_node (tb := 0x0210) (tw := 0x0040) (by decide +kernel) win_N0022)
      (edge_of_node (tb := 0x0201) (tw := 0x0040) (by decide +kernel) win_N0018)
      (edge_of_node (tb := 0x0300) (tw := 0x0040) (by decide +kernel) win_N0024)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0220) (tw := 0x0040) (by decide +kernel) win_N0023)
      (edge_of_node (tb := 0x0202) (tw := 0x0040) (by decide +kernel) win_N0019)
      (edge_of_node (tb := 0x0210) (tw := 0x0040) (by decide +kernel) win_N0022)
      (edge_of_node (tb := 0x0220) (tw := 0x0040) (by decide +kernel) win_N0023)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0204) (tw := 0x0040) (by decide +kernel) win_N0020)
      (edge_of_node (tb := 0x0201) (tw := 0x0040) (by decide +kernel) win_N0018)
      (edge_of_node (tb := 0x0202) (tw := 0x0040) (by decide +kernel) win_N0019)
      (edge_of_node (tb := 0x0204) (tw := 0x0040) (by decide +kernel) win_N0020)
      (edge_of_node (tb := 0x0208) (tw := 0x0040) (by decide +kernel) win_N0021))

end Weak4

/-- 4x4 NoGo 약해결: 빈 판 (흑 차례) 에서 흑이 진다.  진술은 NoGo4.Spec 의 규칙만 쓴다. -/
theorem nogo4x4_weak_solution : NoGo4.WeakSolution4x4 :=
  NoGo4.root_of_edges
    (NoGo4.forall16
      (NoGo4.edge_of_node (tb := 0x0001) (tw := 0x0000) (by decide +kernel) Weak4.win_N0001)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0001) (tw := 0x0000) (by decide +kernel) Weak4.win_N0001)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0020) (tw := 0x0000) (by decide +kernel) Weak4.win_N0003)
      (NoGo4.edge_of_node (tb := 0x0020) (tw := 0x0000) (by decide +kernel) Weak4.win_N0003)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0020) (tw := 0x0000) (by decide +kernel) Weak4.win_N0003)
      (NoGo4.edge_of_node (tb := 0x0020) (tw := 0x0000) (by decide +kernel) Weak4.win_N0003)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0001) (tw := 0x0000) (by decide +kernel) Weak4.win_N0001)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0002) (tw := 0x0000) (by decide +kernel) Weak4.win_N0002)
      (NoGo4.edge_of_node (tb := 0x0001) (tw := 0x0000) (by decide +kernel) Weak4.win_N0001))
