/-
Weak4.R5_03 -- rank 5 전개 노드 42개 (N0122 .. N0169).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
import Weak4.R7_03
import Weak4.R7_04
import Weak4.R7_05
import Weak4.R7_06
import Weak4.R7_07
import Weak4.R7_08
import Weak4.R7_09
import Weak4.R7_10
import Weak4.R7_11
import Weak4.R7_12
import Weak4.R7_13
namespace Weak4
open NoGo4

theorem win_N0122 : WhiteWins 0x1082 0x0101 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1086) (tw := 0x0501) (by decide +kernel) win_N0430)
      (edge_of_node (tb := 0x108A) (tw := 0x0501) (by decide +kernel) win_N0431)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10A2) (tw := 0x0501) (by decide +kernel) win_N0432)
      (edge_of_node (tb := 0x10C2) (tw := 0x0501) (by decide +kernel) win_N0436)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1282) (tw := 0x0501) (by decide +kernel) win_N0445)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1882) (tw := 0x0501) (by decide +kernel) win_N0508)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2098) (tw := 0x0405) (by decide +kernel) win_N0702)
      (edge_of_node (tb := 0x2818) (tw := 0x0405) (by decide +kernel) win_N0756)
      (edge_of_node (tb := 0x2809) (tw := 0x1050) (by decide +kernel) win_N0822))

theorem win_N0126 : WhiteWins 0x10A0 0x0108 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x10A1) (tw := 0x0508) (by decide +kernel) win_N0433)
      (edge_of_node (tb := 0x10A2) (tw := 0x0508) (by decide +kernel) win_N0434)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10B0) (tw := 0x0508) (by decide +kernel) win_N0435)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10E0) (tw := 0x0508) (by decide +kernel) win_N0437)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x12A0) (tw := 0x0508) (by decide +kernel) win_N0446)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0508) (by decide +kernel) win_N0509)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x050C) (tw := 0x10A0) (by decide +kernel) win_N0586)
      (edge_of_node (tb := 0x050A) (tw := 0x10A0) (by decide +kernel) win_N0585)
      (edge_of_node (tb := 0x0509) (tw := 0x10A0) (by decide +kernel) win_N0584))

theorem win_N0127 : WhiteWins 0x10C0 0x0108 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x10C1) (tw := 0x0308) (by decide +kernel) win_N0385)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10D0) (tw := 0x0308) (by decide +kernel) win_N0386)
      (edge_of_node (tb := 0x10E0) (tw := 0x0308) (by decide +kernel) win_N0387)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x14C0) (tw := 0x0308) (by decide +kernel) win_N0419)
      (edge_of_node (tb := 0x18C0) (tw := 0x0308) (by decide +kernel) win_N0480)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x030C) (tw := 0x10C0) (by decide +kernel) win_N0568)
      (edge_of_node (tb := 0x030A) (tw := 0x10C0) (by decide +kernel) win_N0567)
      (edge_of_node (tb := 0x0309) (tw := 0x10C0) (by decide +kernel) win_N0566))

theorem win_N0128 : WhiteWins 0x1201 0x0048 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9500) (tw := 0x0029) (by decide +kernel) win_N0909)
      (edge_of_node (tb := 0x9280) (tw := 0x0049) (by decide +kernel) win_N0899)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8488) (tw := 0x1021) (by decide +kernel) win_N0926)
      (edge_of_node (tb := 0x9600) (tw := 0x0029) (by decide +kernel) win_N0912)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9204) (tw := 0x0049) (by decide +kernel) win_N0896)
      (edge_of_node (tb := 0x80C8) (tw := 0x1201) (by decide +kernel) win_N0925)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9220) (tw := 0x0049) (by decide +kernel) win_N0898)
      (edge_of_node (tb := 0x9202) (tw := 0x0049) (by decide +kernel) win_N0895)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9300) (tw := 0x0049) (by decide +kernel) win_N0900)
      (edge_of_node (tb := 0x9210) (tw := 0x0049) (by decide +kernel) win_N0897)
      (edge_illegal (by decide +kernel)))

theorem win_N0129 : WhiteWins 0x1202 0x0048 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0059) (tw := 0x1A00) (by decide +kernel) win_N0649)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0058) (by decide +kernel) win_N0466)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x005A) (tw := 0x1A00) (by decide +kernel) win_N0650)
      (edge_of_node (tb := 0x1E00) (tw := 0x0058) (by decide +kernel) win_N0492)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A04) (tw := 0x0058) (by decide +kernel) win_N0464)
      (edge_of_node (tb := 0x005C) (tw := 0x1A00) (by decide +kernel) win_N0651)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A20) (tw := 0x0058) (by decide +kernel) win_N0465)
      (edge_of_node (tb := 0x1A02) (tw := 0x0058) (by decide +kernel) win_N0463)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1B00) (tw := 0x0058) (by decide +kernel) win_N0468)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A01) (tw := 0x0058) (by decide +kernel) win_N0462))

theorem win_N0130 : WhiteWins 0x1204 0x0048 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0149) (tw := 0x1280) (by decide +kernel) win_N0574)
      (edge_of_node (tb := 0x1A80) (tw := 0x0148) (by decide +kernel) win_N0472)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x014A) (tw := 0x1280) (by decide +kernel) win_N0575)
      (edge_of_node (tb := 0x1680) (tw := 0x0148) (by decide +kernel) win_N0410)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x014C) (tw := 0x1280) (by decide +kernel) win_N0576)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x12A0) (tw := 0x0148) (by decide +kernel) win_N0376)
      (edge_of_node (tb := 0x1282) (tw := 0x0148) (by decide +kernel) win_N0375)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1281) (tw := 0x0148) (by decide +kernel) win_N0374))

theorem win_N0131 : WhiteWins 0x1210 0x0048 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1211) (tw := 0x0848) (by decide +kernel) win_N0524)
      (edge_of_node (tb := 0x1212) (tw := 0x0848) (by decide +kernel) win_N0525)
      (edge_of_node (tb := 0x1214) (tw := 0x0848) (by decide +kernel) win_N0526)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1230) (tw := 0x0848) (by decide +kernel) win_N0527)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1310) (tw := 0x0848) (by decide +kernel) win_N0530)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1610) (tw := 0x0848) (by decide +kernel) win_N0549)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x084C) (tw := 0x1210) (by decide +kernel) win_N0624)
      (edge_of_node (tb := 0x084A) (tw := 0x1210) (by decide +kernel) win_N0623)
      (edge_of_node (tb := 0x0849) (tw := 0x1210) (by decide +kernel) win_N0622))

theorem win_N0132 : WhiteWins 0x1220 0x0048 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1221) (tw := 0x0448) (by decide +kernel) win_N0438)
      (edge_of_node (tb := 0x1222) (tw := 0x0448) (by decide +kernel) win_N0439)
      (edge_of_node (tb := 0x1680) (tw := 0x0068) (by decide +kernel) win_N0405)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1230) (tw := 0x0448) (by decide +kernel) win_N0440)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1604) (tw := 0x0068) (by decide +kernel) win_N0403)
      (edge_of_node (tb := 0x1320) (tw := 0x0448) (by decide +kernel) win_N0441)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1602) (tw := 0x0068) (by decide +kernel) win_N0402)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x0068) (by decide +kernel) win_N0406)
      (edge_of_node (tb := 0x1610) (tw := 0x0068) (by decide +kernel) win_N0404)
      (edge_of_node (tb := 0x1601) (tw := 0x0068) (by decide +kernel) win_N0401))

theorem win_N0133 : WhiteWins 0x1300 0x0048 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1301) (tw := 0x00C8) (by decide +kernel) win_N0368)
      (edge_of_node (tb := 0x1302) (tw := 0x00C8) (by decide +kernel) win_N0369)
      (edge_of_node (tb := 0x1304) (tw := 0x00C8) (by decide +kernel) win_N0370)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1310) (tw := 0x00C8) (by decide +kernel) win_N0371)
      (edge_of_node (tb := 0x1320) (tw := 0x00C8) (by decide +kernel) win_N0372)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x00C8) (by decide +kernel) win_N0408)
      (edge_of_node (tb := 0x1B00) (tw := 0x00C8) (by decide +kernel) win_N0470)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00CC) (tw := 0x1300) (by decide +kernel) win_N0581)
      (edge_of_node (tb := 0x00CA) (tw := 0x1300) (by decide +kernel) win_N0580)
      (edge_of_node (tb := 0x00C9) (tw := 0x1300) (by decide +kernel) win_N0579))

theorem win_N0134 : WhiteWins 0x1300 0x0088 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1301) (tw := 0x00C8) (by decide +kernel) win_N0368)
      (edge_of_node (tb := 0x1302) (tw := 0x00C8) (by decide +kernel) win_N0369)
      (edge_of_node (tb := 0x1304) (tw := 0x00C8) (by decide +kernel) win_N0370)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1310) (tw := 0x00C8) (by decide +kernel) win_N0371)
      (edge_of_node (tb := 0x1320) (tw := 0x00C8) (by decide +kernel) win_N0372)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x00C8) (by decide +kernel) win_N0408)
      (edge_of_node (tb := 0x1B00) (tw := 0x00C8) (by decide +kernel) win_N0470)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00CC) (tw := 0x1300) (by decide +kernel) win_N0581)
      (edge_of_node (tb := 0x00CA) (tw := 0x1300) (by decide +kernel) win_N0580)
      (edge_of_node (tb := 0x00C9) (tw := 0x1300) (by decide +kernel) win_N0579))

theorem win_N0135 : WhiteWins 0x1280 0x0108 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1281) (tw := 0x0148) (by decide +kernel) win_N0374)
      (edge_of_node (tb := 0x1282) (tw := 0x0148) (by decide +kernel) win_N0375)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x12A0) (tw := 0x0148) (by decide +kernel) win_N0376)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0148) (by decide +kernel) win_N0410)
      (edge_of_node (tb := 0x1A80) (tw := 0x0148) (by decide +kernel) win_N0472)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x014C) (tw := 0x1280) (by decide +kernel) win_N0576)
      (edge_of_node (tb := 0x014A) (tw := 0x1280) (by decide +kernel) win_N0575)
      (edge_of_node (tb := 0x0149) (tw := 0x1280) (by decide +kernel) win_N0574))

theorem win_N0136 : WhiteWins 0x1041 0x0208 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9120) (tw := 0x0409) (by decide +kernel) win_N0914)
      (edge_of_node (tb := 0x90C0) (tw := 0x0209) (by decide +kernel) win_N0907)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80A8) (tw := 0x1401) (by decide +kernel) win_N0928)
      (edge_of_node (tb := 0x9440) (tw := 0x0209) (by decide +kernel) win_N0913)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9044) (tw := 0x0209) (by decide +kernel) win_N0904)
      (edge_of_node (tb := 0x8288) (tw := 0x1041) (by decide +kernel) win_N0923)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9060) (tw := 0x0209) (by decide +kernel) win_N0906)
      (edge_of_node (tb := 0x9042) (tw := 0x0209) (by decide +kernel) win_N0903)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9140) (tw := 0x0209) (by decide +kernel) win_N0908)
      (edge_of_node (tb := 0x9050) (tw := 0x0209) (by decide +kernel) win_N0905)
      (edge_illegal (by decide +kernel)))

theorem win_N0137 : WhiteWins 0x1042 0x0208 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0219) (tw := 0x1840) (by decide +kernel) win_N0642)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18C0) (tw := 0x0218) (by decide +kernel) win_N0477)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x021A) (tw := 0x1840) (by decide +kernel) win_N0643)
      (edge_of_node (tb := 0x1C40) (tw := 0x0218) (by decide +kernel) win_N0494)
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x021C) (tw := 0x1840) (by decide +kernel) win_N0644)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0218) (by decide +kernel) win_N0476)
      (edge_of_node (tb := 0x1842) (tw := 0x0218) (by decide +kernel) win_N0475)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1940) (tw := 0x0218) (by decide +kernel) win_N0478)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1841) (tw := 0x0218) (by decide +kernel) win_N0474))

theorem win_N0138 : WhiteWins 0x1044 0x0208 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0309) (tw := 0x10C0) (by decide +kernel) win_N0566)
      (edge_of_node (tb := 0x18C0) (tw := 0x0308) (by decide +kernel) win_N0480)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x030A) (tw := 0x10C0) (by decide +kernel) win_N0567)
      (edge_of_node (tb := 0x14C0) (tw := 0x0308) (by decide +kernel) win_N0419)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x030C) (tw := 0x10C0) (by decide +kernel) win_N0568)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10E0) (tw := 0x0308) (by decide +kernel) win_N0387)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10D0) (tw := 0x0308) (by decide +kernel) win_N0386)
      (edge_of_node (tb := 0x10C1) (tw := 0x0308) (by decide +kernel) win_N0385))

theorem win_N0139 : WhiteWins 0x1050 0x0208 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1051) (tw := 0x0A08) (by decide +kernel) win_N0532)
      (edge_of_node (tb := 0x1052) (tw := 0x0A08) (by decide +kernel) win_N0533)
      (edge_of_node (tb := 0x1054) (tw := 0x0A08) (by decide +kernel) win_N0534)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1070) (tw := 0x0A08) (by decide +kernel) win_N0535)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10D0) (tw := 0x0A08) (by decide +kernel) win_N0536)
      (edge_of_node (tb := 0x1150) (tw := 0x0A08) (by decide +kernel) win_N0538)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1450) (tw := 0x0A08) (by decide +kernel) win_N0550)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0A0C) (tw := 0x1050) (by decide +kernel) win_N0621)
      (edge_of_node (tb := 0x0A0A) (tw := 0x1050) (by decide +kernel) win_N0620)
      (edge_of_node (tb := 0x0A09) (tw := 0x1050) (by decide +kernel) win_N0619))

theorem win_N0140 : WhiteWins 0x1060 0x0208 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1061) (tw := 0x0608) (by decide +kernel) win_N0447)
      (edge_of_node (tb := 0x1062) (tw := 0x0608) (by decide +kernel) win_N0448)
      (edge_of_node (tb := 0x14C0) (tw := 0x0228) (by decide +kernel) win_N0415)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1070) (tw := 0x0608) (by decide +kernel) win_N0449)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1444) (tw := 0x0228) (by decide +kernel) win_N0413)
      (edge_of_node (tb := 0x1160) (tw := 0x0608) (by decide +kernel) win_N0450)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1442) (tw := 0x0228) (by decide +kernel) win_N0412)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x0228) (by decide +kernel) win_N0416)
      (edge_of_node (tb := 0x1450) (tw := 0x0228) (by decide +kernel) win_N0414)
      (edge_of_node (tb := 0x1441) (tw := 0x0228) (by decide +kernel) win_N0411))

theorem win_N0141 : WhiteWins 0x1140 0x0208 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1141) (tw := 0x0288) (by decide +kernel) win_N0378)
      (edge_of_node (tb := 0x1142) (tw := 0x0288) (by decide +kernel) win_N0379)
      (edge_of_node (tb := 0x1144) (tw := 0x0288) (by decide +kernel) win_N0380)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1150) (tw := 0x0288) (by decide +kernel) win_N0382)
      (edge_of_node (tb := 0x1160) (tw := 0x0288) (by decide +kernel) win_N0383)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x0288) (by decide +kernel) win_N0418)
      (edge_of_node (tb := 0x1940) (tw := 0x0288) (by decide +kernel) win_N0479)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x028C) (tw := 0x1140) (by decide +kernel) win_N0573)
      (edge_of_node (tb := 0x028A) (tw := 0x1140) (by decide +kernel) win_N0572)
      (edge_of_node (tb := 0x0289) (tw := 0x1140) (by decide +kernel) win_N0571))

theorem win_N0142 : WhiteWins 0x1401 0x0028 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9140) (tw := 0x0209) (by decide +kernel) win_N0908)
      (edge_of_node (tb := 0x9050) (tw := 0x0209) (by decide +kernel) win_N0905)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8288) (tw := 0x1041) (by decide +kernel) win_N0923)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9060) (tw := 0x0209) (by decide +kernel) win_N0906)
      (edge_of_node (tb := 0x9042) (tw := 0x0209) (by decide +kernel) win_N0903)
      (edge_of_node (tb := 0x80A8) (tw := 0x1401) (by decide +kernel) win_N0928)
      (edge_of_node (tb := 0x9440) (tw := 0x0209) (by decide +kernel) win_N0913)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9044) (tw := 0x0209) (by decide +kernel) win_N0904)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9120) (tw := 0x0409) (by decide +kernel) win_N0914)
      (edge_of_node (tb := 0x90C0) (tw := 0x0209) (by decide +kernel) win_N0907)
      (edge_illegal (by decide +kernel)))

theorem win_N0143 : WhiteWins 0x1402 0x0028 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0419) (tw := 0x1820) (by decide +kernel) win_N0656)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0418) (by decide +kernel) win_N0503)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x041A) (tw := 0x1820) (by decide +kernel) win_N0657)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0418) (by decide +kernel) win_N0501)
      (edge_of_node (tb := 0x1824) (tw := 0x0418) (by decide +kernel) win_N0499)
      (edge_of_node (tb := 0x041C) (tw := 0x1820) (by decide +kernel) win_N0658)
      (edge_of_node (tb := 0x1A20) (tw := 0x0418) (by decide +kernel) win_N0511)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1822) (tw := 0x0418) (by decide +kernel) win_N0498)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0418) (by decide +kernel) win_N0505)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1821) (tw := 0x0418) (by decide +kernel) win_N0497))

theorem win_N0144 : WhiteWins 0x1404 0x0028 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0509) (tw := 0x10A0) (by decide +kernel) win_N0584)
      (edge_of_node (tb := 0x18A0) (tw := 0x0508) (by decide +kernel) win_N0509)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x050A) (tw := 0x10A0) (by decide +kernel) win_N0585)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10E0) (tw := 0x0508) (by decide +kernel) win_N0437)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x050C) (tw := 0x10A0) (by decide +kernel) win_N0586)
      (edge_of_node (tb := 0x12A0) (tw := 0x0508) (by decide +kernel) win_N0446)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10A2) (tw := 0x0508) (by decide +kernel) win_N0434)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10B0) (tw := 0x0508) (by decide +kernel) win_N0435)
      (edge_of_node (tb := 0x10A1) (tw := 0x0508) (by decide +kernel) win_N0433))

theorem win_N0145 : WhiteWins 0x1410 0x0028 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1411) (tw := 0x0828) (by decide +kernel) win_N0539)
      (edge_of_node (tb := 0x1412) (tw := 0x0828) (by decide +kernel) win_N0540)
      (edge_of_node (tb := 0x1414) (tw := 0x0828) (by decide +kernel) win_N0541)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1450) (tw := 0x0828) (by decide +kernel) win_N0542)
      (edge_of_node (tb := 0x1490) (tw := 0x0828) (by decide +kernel) win_N0543)
      (edge_of_node (tb := 0x1510) (tw := 0x0828) (by decide +kernel) win_N0546)
      (edge_of_node (tb := 0x1610) (tw := 0x0828) (by decide +kernel) win_N0548)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x082C) (tw := 0x1410) (by decide +kernel) win_N0631)
      (edge_of_node (tb := 0x082A) (tw := 0x1410) (by decide +kernel) win_N0630)
      (edge_of_node (tb := 0x0829) (tw := 0x1410) (by decide +kernel) win_N0629))

theorem win_N0146 : WhiteWins 0x1440 0x0028 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1441) (tw := 0x0228) (by decide +kernel) win_N0411)
      (edge_of_node (tb := 0x1442) (tw := 0x0228) (by decide +kernel) win_N0412)
      (edge_of_node (tb := 0x1444) (tw := 0x0228) (by decide +kernel) win_N0413)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1450) (tw := 0x0228) (by decide +kernel) win_N0414)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x14C0) (tw := 0x0228) (by decide +kernel) win_N0415)
      (edge_of_node (tb := 0x1540) (tw := 0x0228) (by decide +kernel) win_N0416)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1062) (tw := 0x0608) (by decide +kernel) win_N0448)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1160) (tw := 0x0608) (by decide +kernel) win_N0450)
      (edge_of_node (tb := 0x1070) (tw := 0x0608) (by decide +kernel) win_N0449)
      (edge_of_node (tb := 0x1061) (tw := 0x0608) (by decide +kernel) win_N0447))

theorem win_N0147 : WhiteWins 0x1480 0x0028 :=
  node_of_edges' (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1481) (tw := 0x0128) (by decide +kernel) win_N0397)
      (edge_of_node (tb := 0x1482) (tw := 0x0128) (by decide +kernel) win_N0398)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1490) (tw := 0x0128) (by decide +kernel) win_N0399)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x14C0) (tw := 0x0128) (by decide +kernel) win_N0400)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0128) (by decide +kernel) win_N0409)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C80) (tw := 0x0128) (by decide +kernel) win_N0490)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x012C) (tw := 0x1480) (by decide +kernel) win_N0594)
      (edge_of_node (tb := 0x012A) (tw := 0x1480) (by decide +kernel) win_N0593)
      (edge_of_node (tb := 0x0129) (tw := 0x1480) (by decide +kernel) win_N0592))

theorem win_N0148 : WhiteWins 0x1500 0x0028 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1501) (tw := 0x00A8) (by decide +kernel) win_N0389)
      (edge_of_node (tb := 0x1502) (tw := 0x00A8) (by decide +kernel) win_N0390)
      (edge_of_node (tb := 0x1504) (tw := 0x00A8) (by decide +kernel) win_N0391)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1510) (tw := 0x00A8) (by decide +kernel) win_N0393)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x00A8) (by decide +kernel) win_N0395)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x00A8) (by decide +kernel) win_N0407)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1D00) (tw := 0x00A8) (by decide +kernel) win_N0488)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00AC) (tw := 0x1500) (by decide +kernel) win_N0599)
      (edge_of_node (tb := 0x00AA) (tw := 0x1500) (by decide +kernel) win_N0598)
      (edge_of_node (tb := 0x00A9) (tw := 0x1500) (by decide +kernel) win_N0597))

theorem win_N0149 : WhiteWins 0x1500 0x0088 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1501) (tw := 0x00A8) (by decide +kernel) win_N0389)
      (edge_of_node (tb := 0x1502) (tw := 0x00A8) (by decide +kernel) win_N0390)
      (edge_of_node (tb := 0x1504) (tw := 0x00A8) (by decide +kernel) win_N0391)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1510) (tw := 0x00A8) (by decide +kernel) win_N0393)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x00A8) (by decide +kernel) win_N0395)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x00A8) (by decide +kernel) win_N0407)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1D00) (tw := 0x00A8) (by decide +kernel) win_N0488)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00AC) (tw := 0x1500) (by decide +kernel) win_N0599)
      (edge_of_node (tb := 0x00AA) (tw := 0x1500) (by decide +kernel) win_N0598)
      (edge_of_node (tb := 0x00A9) (tw := 0x1500) (by decide +kernel) win_N0597))

theorem win_N0150 : WhiteWins 0x1480 0x0108 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1481) (tw := 0x0128) (by decide +kernel) win_N0397)
      (edge_of_node (tb := 0x1482) (tw := 0x0128) (by decide +kernel) win_N0398)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1490) (tw := 0x0128) (by decide +kernel) win_N0399)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x14C0) (tw := 0x0128) (by decide +kernel) win_N0400)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0128) (by decide +kernel) win_N0409)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C80) (tw := 0x0128) (by decide +kernel) win_N0490)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x012C) (tw := 0x1480) (by decide +kernel) win_N0594)
      (edge_of_node (tb := 0x012A) (tw := 0x1480) (by decide +kernel) win_N0593)
      (edge_of_node (tb := 0x0129) (tw := 0x1480) (by decide +kernel) win_N0592))

theorem win_N0151 : WhiteWins 0x1600 0x0028 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1601) (tw := 0x0068) (by decide +kernel) win_N0401)
      (edge_of_node (tb := 0x1602) (tw := 0x0068) (by decide +kernel) win_N0402)
      (edge_of_node (tb := 0x1604) (tw := 0x0068) (by decide +kernel) win_N0403)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1610) (tw := 0x0068) (by decide +kernel) win_N0404)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0068) (by decide +kernel) win_N0405)
      (edge_of_node (tb := 0x1700) (tw := 0x0068) (by decide +kernel) win_N0406)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1222) (tw := 0x0448) (by decide +kernel) win_N0439)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1320) (tw := 0x0448) (by decide +kernel) win_N0441)
      (edge_of_node (tb := 0x1230) (tw := 0x0448) (by decide +kernel) win_N0440)
      (edge_of_node (tb := 0x1221) (tw := 0x0448) (by decide +kernel) win_N0438))

theorem win_N0152 : WhiteWins 0x1021 0x0408 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9300) (tw := 0x0049) (by decide +kernel) win_N0900)
      (edge_of_node (tb := 0x9210) (tw := 0x0049) (by decide +kernel) win_N0897)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80C8) (tw := 0x1201) (by decide +kernel) win_N0925)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9220) (tw := 0x0049) (by decide +kernel) win_N0898)
      (edge_of_node (tb := 0x9202) (tw := 0x0049) (by decide +kernel) win_N0895)
      (edge_of_node (tb := 0x8488) (tw := 0x1021) (by decide +kernel) win_N0926)
      (edge_of_node (tb := 0x9600) (tw := 0x0029) (by decide +kernel) win_N0912)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9204) (tw := 0x0049) (by decide +kernel) win_N0896)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9500) (tw := 0x0029) (by decide +kernel) win_N0909)
      (edge_of_node (tb := 0x9280) (tw := 0x0049) (by decide +kernel) win_N0899)
      (edge_illegal (by decide +kernel)))

theorem win_N0153 : WhiteWins 0x1022 0x0408 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0039) (tw := 0x1C00) (by decide +kernel) win_N0663)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C80) (tw := 0x0038) (by decide +kernel) win_N0485)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x003A) (tw := 0x1C00) (by decide +kernel) win_N0664)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C40) (tw := 0x0038) (by decide +kernel) win_N0484)
      (edge_of_node (tb := 0x1C04) (tw := 0x0038) (by decide +kernel) win_N0483)
      (edge_of_node (tb := 0x003C) (tw := 0x1C00) (by decide +kernel) win_N0665)
      (edge_of_node (tb := 0x1E00) (tw := 0x0038) (by decide +kernel) win_N0491)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C02) (tw := 0x0038) (by decide +kernel) win_N0482)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1D00) (tw := 0x0038) (by decide +kernel) win_N0486)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C01) (tw := 0x0038) (by decide +kernel) win_N0481))

theorem win_N0154 : WhiteWins 0x1030 0x0408 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1031) (tw := 0x0C08) (by decide +kernel) win_N0551)
      (edge_of_node (tb := 0x1032) (tw := 0x0C08) (by decide +kernel) win_N0552)
      (edge_of_node (tb := 0x1034) (tw := 0x0C08) (by decide +kernel) win_N0553)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1070) (tw := 0x0C08) (by decide +kernel) win_N0554)
      (edge_of_node (tb := 0x10B0) (tw := 0x0C08) (by decide +kernel) win_N0555)
      (edge_of_node (tb := 0x1130) (tw := 0x0C08) (by decide +kernel) win_N0557)
      (edge_of_node (tb := 0x1230) (tw := 0x0C08) (by decide +kernel) win_N0558)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C0C) (tw := 0x1030) (by decide +kernel) win_N0628)
      (edge_of_node (tb := 0x0C0A) (tw := 0x1030) (by decide +kernel) win_N0627)
      (edge_of_node (tb := 0x0C09) (tw := 0x1030) (by decide +kernel) win_N0626))

theorem win_N0155 : WhiteWins 0x1120 0x0408 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1121) (tw := 0x0488) (by decide +kernel) win_N0424)
      (edge_of_node (tb := 0x1122) (tw := 0x0488) (by decide +kernel) win_N0425)
      (edge_of_node (tb := 0x1124) (tw := 0x0488) (by decide +kernel) win_N0426)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1130) (tw := 0x0488) (by decide +kernel) win_N0427)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1160) (tw := 0x0488) (by decide +kernel) win_N0429)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1320) (tw := 0x0488) (by decide +kernel) win_N0444)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0488) (by decide +kernel) win_N0507)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x048C) (tw := 0x1120) (by decide +kernel) win_N0591)
      (edge_of_node (tb := 0x048A) (tw := 0x1120) (by decide +kernel) win_N0590)
      (edge_of_node (tb := 0x0489) (tw := 0x1120) (by decide +kernel) win_N0589))

theorem win_N0156 : WhiteWins 0x1804 0x0012 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x180C) (tw := 0x0412) (by decide +kernel) win_N0495)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1824) (tw := 0x0412) (by decide +kernel) win_N0496)
      (edge_of_node (tb := 0x1844) (tw := 0x0412) (by decide +kernel) win_N0500)
      (edge_of_node (tb := 0x1884) (tw := 0x0412) (by decide +kernel) win_N0502)
      (edge_of_node (tb := 0x1904) (tw := 0x0412) (by decide +kernel) win_N0504)
      (edge_of_node (tb := 0x1A04) (tw := 0x0412) (by decide +kernel) win_N0510)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2811) (tw := 0x0284) (by decide +kernel) win_N0741)
      (edge_of_node (tb := 0x2901) (tw := 0x0284) (by decide +kernel) win_N0744)
      (edge_of_node (tb := 0x3801) (tw := 0x0284) (by decide +kernel) win_N0801))

theorem win_N0160 : WhiteWins 0x1820 0x0018 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1821) (tw := 0x0418) (by decide +kernel) win_N0497)
      (edge_of_node (tb := 0x1822) (tw := 0x0418) (by decide +kernel) win_N0498)
      (edge_of_node (tb := 0x1824) (tw := 0x0418) (by decide +kernel) win_N0499)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0418) (by decide +kernel) win_N0501)
      (edge_of_node (tb := 0x18A0) (tw := 0x0418) (by decide +kernel) win_N0503)
      (edge_of_node (tb := 0x1920) (tw := 0x0418) (by decide +kernel) win_N0505)
      (edge_of_node (tb := 0x1A20) (tw := 0x0418) (by decide +kernel) win_N0511)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x041C) (tw := 0x1820) (by decide +kernel) win_N0658)
      (edge_of_node (tb := 0x041A) (tw := 0x1820) (by decide +kernel) win_N0657)
      (edge_of_node (tb := 0x0419) (tw := 0x1820) (by decide +kernel) win_N0656))

theorem win_N0161 : WhiteWins 0x1840 0x0018 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1841) (tw := 0x0218) (by decide +kernel) win_N0474)
      (edge_of_node (tb := 0x1842) (tw := 0x0218) (by decide +kernel) win_N0475)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0218) (by decide +kernel) win_N0476)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18C0) (tw := 0x0218) (by decide +kernel) win_N0477)
      (edge_of_node (tb := 0x1940) (tw := 0x0218) (by decide +kernel) win_N0478)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C40) (tw := 0x0218) (by decide +kernel) win_N0494)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x021C) (tw := 0x1840) (by decide +kernel) win_N0644)
      (edge_of_node (tb := 0x021A) (tw := 0x1840) (by decide +kernel) win_N0643)
      (edge_of_node (tb := 0x0219) (tw := 0x1840) (by decide +kernel) win_N0642))

theorem win_N0162 : WhiteWins 0x1880 0x0018 :=
  node_of_edges' (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1881) (tw := 0x0118) (by decide +kernel) win_N0458)
      (edge_of_node (tb := 0x1882) (tw := 0x0118) (by decide +kernel) win_N0459)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0118) (by decide +kernel) win_N0460)
      (edge_of_node (tb := 0x18C0) (tw := 0x0118) (by decide +kernel) win_N0461)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0118) (by decide +kernel) win_N0471)
      (edge_of_node (tb := 0x1C80) (tw := 0x0118) (by decide +kernel) win_N0489)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x011C) (tw := 0x1880) (by decide +kernel) win_N0638)
      (edge_of_node (tb := 0x011A) (tw := 0x1880) (by decide +kernel) win_N0637)
      (edge_of_node (tb := 0x0119) (tw := 0x1880) (by decide +kernel) win_N0636))

theorem win_N0163 : WhiteWins 0x1900 0x0018 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1901) (tw := 0x0098) (by decide +kernel) win_N0453)
      (edge_of_node (tb := 0x1902) (tw := 0x0098) (by decide +kernel) win_N0454)
      (edge_of_node (tb := 0x1904) (tw := 0x0098) (by decide +kernel) win_N0455)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0098) (by decide +kernel) win_N0456)
      (edge_of_node (tb := 0x1940) (tw := 0x0098) (by decide +kernel) win_N0457)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1B00) (tw := 0x0098) (by decide +kernel) win_N0469)
      (edge_of_node (tb := 0x1D00) (tw := 0x0098) (by decide +kernel) win_N0487)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x009C) (tw := 0x1900) (by decide +kernel) win_N0641)
      (edge_of_node (tb := 0x009A) (tw := 0x1900) (by decide +kernel) win_N0640)
      (edge_of_node (tb := 0x0099) (tw := 0x1900) (by decide +kernel) win_N0639))

theorem win_N0164 : WhiteWins 0x1900 0x0088 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1901) (tw := 0x0098) (by decide +kernel) win_N0453)
      (edge_of_node (tb := 0x1902) (tw := 0x0098) (by decide +kernel) win_N0454)
      (edge_of_node (tb := 0x1904) (tw := 0x0098) (by decide +kernel) win_N0455)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0098) (by decide +kernel) win_N0456)
      (edge_of_node (tb := 0x1940) (tw := 0x0098) (by decide +kernel) win_N0457)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1B00) (tw := 0x0098) (by decide +kernel) win_N0469)
      (edge_of_node (tb := 0x1D00) (tw := 0x0098) (by decide +kernel) win_N0487)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x009C) (tw := 0x1900) (by decide +kernel) win_N0641)
      (edge_of_node (tb := 0x009A) (tw := 0x1900) (by decide +kernel) win_N0640)
      (edge_of_node (tb := 0x0099) (tw := 0x1900) (by decide +kernel) win_N0639))

theorem win_N0165 : WhiteWins 0x1880 0x0108 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1881) (tw := 0x0118) (by decide +kernel) win_N0458)
      (edge_of_node (tb := 0x1882) (tw := 0x0118) (by decide +kernel) win_N0459)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0118) (by decide +kernel) win_N0460)
      (edge_of_node (tb := 0x18C0) (tw := 0x0118) (by decide +kernel) win_N0461)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0118) (by decide +kernel) win_N0471)
      (edge_of_node (tb := 0x1C80) (tw := 0x0118) (by decide +kernel) win_N0489)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x011C) (tw := 0x1880) (by decide +kernel) win_N0638)
      (edge_of_node (tb := 0x011A) (tw := 0x1880) (by decide +kernel) win_N0637)
      (edge_of_node (tb := 0x0119) (tw := 0x1880) (by decide +kernel) win_N0636))

theorem win_N0166 : WhiteWins 0x1A00 0x0018 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1A01) (tw := 0x0058) (by decide +kernel) win_N0462)
      (edge_of_node (tb := 0x1A02) (tw := 0x0058) (by decide +kernel) win_N0463)
      (edge_of_node (tb := 0x1A04) (tw := 0x0058) (by decide +kernel) win_N0464)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A20) (tw := 0x0058) (by decide +kernel) win_N0465)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0058) (by decide +kernel) win_N0466)
      (edge_of_node (tb := 0x1B00) (tw := 0x0058) (by decide +kernel) win_N0468)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1E00) (tw := 0x0058) (by decide +kernel) win_N0492)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x005C) (tw := 0x1A00) (by decide +kernel) win_N0651)
      (edge_of_node (tb := 0x005A) (tw := 0x1A00) (by decide +kernel) win_N0650)
      (edge_of_node (tb := 0x0059) (tw := 0x1A00) (by decide +kernel) win_N0649))

theorem win_N0167 : WhiteWins 0x1C00 0x0018 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1C01) (tw := 0x0038) (by decide +kernel) win_N0481)
      (edge_of_node (tb := 0x1C02) (tw := 0x0038) (by decide +kernel) win_N0482)
      (edge_of_node (tb := 0x1C04) (tw := 0x0038) (by decide +kernel) win_N0483)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C40) (tw := 0x0038) (by decide +kernel) win_N0484)
      (edge_of_node (tb := 0x1C80) (tw := 0x0038) (by decide +kernel) win_N0485)
      (edge_of_node (tb := 0x1D00) (tw := 0x0038) (by decide +kernel) win_N0486)
      (edge_of_node (tb := 0x1E00) (tw := 0x0038) (by decide +kernel) win_N0491)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x003C) (tw := 0x1C00) (by decide +kernel) win_N0665)
      (edge_of_node (tb := 0x003A) (tw := 0x1C00) (by decide +kernel) win_N0664)
      (edge_of_node (tb := 0x0039) (tw := 0x1C00) (by decide +kernel) win_N0663))

theorem win_N0168 : WhiteWins 0x1011 0x0808 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x808C) (tw := 0x1101) (by decide +kernel) win_N0919)
      (edge_of_node (tb := 0x808A) (tw := 0x1101) (by decide +kernel) win_N0918)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80C8) (tw := 0x1101) (by decide +kernel) win_N0922)
      (edge_of_node (tb := 0x80A8) (tw := 0x1101) (by decide +kernel) win_N0921)
      (edge_of_node (tb := 0x8098) (tw := 0x1101) (by decide +kernel) win_N0920)
      (edge_of_node (tb := 0x8888) (tw := 0x1011) (by decide +kernel) win_N0931)
      (edge_of_node (tb := 0x8488) (tw := 0x1101) (by decide +kernel) win_N0927)
      (edge_of_node (tb := 0x8288) (tw := 0x1101) (by decide +kernel) win_N0924)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x880C) (tw := 0x1011) (by decide +kernel) win_N0930)
      (edge_of_node (tb := 0x880A) (tw := 0x1011) (by decide +kernel) win_N0929)
      (edge_illegal (by decide +kernel)))

theorem win_N0169 : WhiteWins 0x1012 0x0808 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1013) (tw := 0x4808) (by decide +kernel) win_N0884)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5880) (tw := 0x001A) (by decide +kernel) win_N0868)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5C00) (tw := 0x001A) (by decide +kernel) win_N0872)
      (edge_of_node (tb := 0x5840) (tw := 0x001A) (by decide +kernel) win_N0867)
      (edge_of_node (tb := 0x5804) (tw := 0x001A) (by decide +kernel) win_N0865)
      (edge_of_node (tb := 0x4888) (tw := 0x1012) (by decide +kernel) win_N0880)
      (edge_of_node (tb := 0x5A00) (tw := 0x001A) (by decide +kernel) win_N0871)
      (edge_of_node (tb := 0x5820) (tw := 0x001A) (by decide +kernel) win_N0866)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5900) (tw := 0x001A) (by decide +kernel) win_N0870)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel)))

end Weak4
