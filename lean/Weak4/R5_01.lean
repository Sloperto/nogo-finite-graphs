/-
Weak4.R5_01 -- rank 5 전개 노드 43개 (N0034 .. N0076).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
import Weak4.R7_01
import Weak4.R7_02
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

theorem win_N0034 : WhiteWins 0x0103 0x0084 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x088C) (tw := 0x1012) (by decide +kernel) win_N0602)
      (edge_of_node (tb := 0x084C) (tw := 0x1012) (by decide +kernel) win_N0601)
      (edge_of_node (tb := 0x082C) (tw := 0x1012) (by decide +kernel) win_N0600)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C0C) (tw := 0x1012) (by decide +kernel) win_N0625)
      (edge_of_node (tb := 0x0A0C) (tw := 0x1012) (by decide +kernel) win_N0618)
      (edge_of_node (tb := 0x090C) (tw := 0x1012) (by decide +kernel) win_N0603)
      (edge_of_node (tb := 0x008B) (tw := 0x5800) (by decide +kernel) win_N0885)
      (edge_of_node (tb := 0x5900) (tw := 0x001A) (by decide +kernel) win_N0870)
      (edge_of_node (tb := 0x280C) (tw := 0x1012) (by decide +kernel) win_N0814)
      (edge_illegal (by decide +kernel)))

theorem win_N0035 : WhiteWins 0x0112 0x0084 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0113) (tw := 0x1084) (by decide +kernel) win_N0559)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0132) (tw := 0x1084) (by decide +kernel) win_N0561)
      (edge_of_node (tb := 0x0152) (tw := 0x1084) (by decide +kernel) win_N0563)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0312) (tw := 0x1084) (by decide +kernel) win_N0565)
      (edge_of_node (tb := 0x0512) (tw := 0x1084) (by decide +kernel) win_N0583)
      (edge_of_node (tb := 0x0912) (tw := 0x1084) (by decide +kernel) win_N0605)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0816) (tw := 0x2108) (by decide +kernel) win_N0846)
      (edge_of_node (tb := 0x6801) (tw := 0x1084) (by decide +kernel) win_N0882))

theorem win_N0036 : WhiteWins 0x0122 0x0084 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0123) (tw := 0x0484) (by decide +kernel) win_N0271)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0132) (tw := 0x0484) (by decide +kernel) win_N0272)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0162) (tw := 0x0484) (by decide +kernel) win_N0273)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0322) (tw := 0x0484) (by decide +kernel) win_N0279)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0944) (tw := 0x0212) (by decide +kernel) win_N0316)
      (edge_of_node (tb := 0x1122) (tw := 0x0484) (by decide +kernel) win_N0423)
      (edge_of_node (tb := 0x2122) (tw := 0x0484) (by decide +kernel) win_N0707)
      (edge_of_node (tb := 0x2844) (tw := 0x0212) (by decide +kernel) win_N0740)
      (edge_of_node (tb := 0x1844) (tw := 0x0212) (by decide +kernel) win_N0473))

theorem win_N0037 : WhiteWins 0x0142 0x0084 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0143) (tw := 0x0284) (by decide +kernel) win_N0221)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0152) (tw := 0x0284) (by decide +kernel) win_N0223)
      (edge_of_node (tb := 0x0162) (tw := 0x0284) (by decide +kernel) win_N0225)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0542) (tw := 0x0284) (by decide +kernel) win_N0258)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x1142) (tw := 0x0284) (by decide +kernel) win_N0377)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x2850) (tw := 0x0284) (by decide +kernel) win_N0743)
      (edge_of_node (tb := 0x1824) (tw := 0x0412) (by decide +kernel) win_N0496))

theorem win_N0038 : WhiteWins 0x0086 0x0101 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3110) (tw := 0x0085) (by decide +kernel) win_N0776)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0085) (by decide +kernel) win_N0666)
      (edge_of_node (tb := 0x2310) (tw := 0x0085) (by decide +kernel) win_N0671)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2150) (tw := 0x0085) (by decide +kernel) win_N0667)
      (edge_of_node (tb := 0x2510) (tw := 0x0085) (by decide +kernel) win_N0688)
      (edge_of_node (tb := 0x0886) (tw := 0x2101) (by decide +kernel) win_N0847)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2910) (tw := 0x0085) (by decide +kernel) win_N0716)
      (edge_of_node (tb := 0x5880) (tw := 0x001A) (by decide +kernel) win_N0868))

theorem win_N0039 : WhiteWins 0x008A 0x0101 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x008E) (tw := 0x0141) (by decide +kernel) win_N0216)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00AA) (tw := 0x0141) (by decide +kernel) win_N0217)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x028A) (tw := 0x0141) (by decide +kernel) win_N0219)
      (edge_of_node (tb := 0x048A) (tw := 0x0141) (by decide +kernel) win_N0240)
      (edge_of_node (tb := 0x088A) (tw := 0x0141) (by decide +kernel) win_N0302)
      (edge_of_node (tb := 0x108A) (tw := 0x0141) (by decide +kernel) win_N0366)
      (edge_of_node (tb := 0x208A) (tw := 0x0141) (by decide +kernel) win_N0669)
      (edge_of_node (tb := 0x2015) (tw := 0x0828) (by decide +kernel) win_N0761)
      (edge_of_node (tb := 0x1015) (tw := 0x0828) (by decide +kernel) win_N0512))

theorem win_N0040 : WhiteWins 0x00A2 0x0101 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00A6) (tw := 0x0501) (by decide +kernel) win_N0274)
      (edge_of_node (tb := 0x00AA) (tw := 0x0501) (by decide +kernel) win_N0275)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00E2) (tw := 0x0501) (by decide +kernel) win_N0276)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02A2) (tw := 0x0501) (by decide +kernel) win_N0286)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08A2) (tw := 0x0501) (by decide +kernel) win_N0347)
      (edge_of_node (tb := 0x10A2) (tw := 0x0501) (by decide +kernel) win_N0432)
      (edge_of_node (tb := 0x20B0) (tw := 0x0405) (by decide +kernel) win_N0703)
      (edge_of_node (tb := 0x2830) (tw := 0x0405) (by decide +kernel) win_N0757)
      (edge_of_node (tb := 0x1054) (tw := 0x0A08) (by decide +kernel) win_N0534))

theorem win_N0041 : WhiteWins 0x00C2 0x0101 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00C6) (tw := 0x0301) (by decide +kernel) win_N0227)
      (edge_of_node (tb := 0x00CA) (tw := 0x0301) (by decide +kernel) win_N0228)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00E2) (tw := 0x0301) (by decide +kernel) win_N0229)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x04C2) (tw := 0x0301) (by decide +kernel) win_N0265)
      (edge_of_node (tb := 0x08C2) (tw := 0x0301) (by decide +kernel) win_N0321)
      (edge_of_node (tb := 0x10C2) (tw := 0x0301) (by decide +kernel) win_N0384)
      (edge_of_node (tb := 0x2290) (tw := 0x0045) (by decide +kernel) win_N0670)
      (edge_of_node (tb := 0x2A10) (tw := 0x0045) (by decide +kernel) win_N0728)
      (edge_of_node (tb := 0x1034) (tw := 0x0C08) (by decide +kernel) win_N0553))

theorem win_N0042 : WhiteWins 0x0302 0x0084 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0303) (tw := 0x0484) (by decide +kernel) win_N0277)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0312) (tw := 0x0484) (by decide +kernel) win_N0278)
      (edge_of_node (tb := 0x0322) (tw := 0x0484) (by decide +kernel) win_N0279)
      (edge_of_node (tb := 0x0342) (tw := 0x0484) (by decide +kernel) win_N0280)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0D04) (tw := 0x0212) (by decide +kernel) win_N0343)
      (edge_of_node (tb := 0x1302) (tw := 0x0484) (by decide +kernel) win_N0442)
      (edge_of_node (tb := 0x2302) (tw := 0x0484) (by decide +kernel) win_N0715)
      (edge_of_node (tb := 0x2A10) (tw := 0x00A4) (by decide +kernel) win_N0734)
      (edge_of_node (tb := 0x1C04) (tw := 0x0212) (by decide +kernel) win_N0493))

theorem win_N0043 : WhiteWins 0x0301 0x00C0 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C0C) (tw := 0x1030) (by decide +kernel) win_N0628)
      (edge_of_node (tb := 0x0C0A) (tw := 0x1030) (by decide +kernel) win_N0627)
      (edge_of_node (tb := 0x0C09) (tw := 0x1030) (by decide +kernel) win_N0626)
      (edge_of_node (tb := 0x1130) (tw := 0x0C08) (by decide +kernel) win_N0557)
      (edge_of_node (tb := 0x1230) (tw := 0x0C08) (by decide +kernel) win_N0558)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1070) (tw := 0x0C08) (by decide +kernel) win_N0554)
      (edge_of_node (tb := 0x10B0) (tw := 0x0C08) (by decide +kernel) win_N0555)
      (edge_of_node (tb := 0x1031) (tw := 0x0C08) (by decide +kernel) win_N0551)
      (edge_of_node (tb := 0x1032) (tw := 0x0C08) (by decide +kernel) win_N0552)
      (edge_of_node (tb := 0x1034) (tw := 0x0C08) (by decide +kernel) win_N0553)
      (edge_illegal (by decide +kernel)))

theorem win_N0044 : WhiteWins 0x0302 0x00C0 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3030) (tw := 0x0C04) (by decide +kernel) win_N0813)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A80) (tw := 0x0054) (by decide +kernel) win_N0733)
      (edge_of_node (tb := 0x2A08) (tw := 0x0054) (by decide +kernel) win_N0731)
      (edge_of_node (tb := 0x2130) (tw := 0x0C04) (by decide +kernel) win_N0773)
      (edge_of_node (tb := 0x2E00) (tw := 0x0054) (by decide +kernel) win_N0755)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A20) (tw := 0x0054) (by decide +kernel) win_N0732)
      (edge_of_node (tb := 0x2A02) (tw := 0x0054) (by decide +kernel) win_N0730)
      (edge_of_node (tb := 0x2031) (tw := 0x0C04) (by decide +kernel) win_N0772)
      (edge_of_node (tb := 0x2B00) (tw := 0x0054) (by decide +kernel) win_N0736)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A01) (tw := 0x0054) (by decide +kernel) win_N0729))

theorem win_N0045 : WhiteWins 0x0304 0x00C0 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0305) (tw := 0x20C0) (by decide +kernel) win_N0838)
      (edge_of_node (tb := 0x2A80) (tw := 0x0144) (by decide +kernel) win_N0738)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2288) (tw := 0x0144) (by decide +kernel) win_N0680)
      (edge_of_node (tb := 0x28C0) (tw := 0x0304) (by decide +kernel) win_N0745)
      (edge_of_node (tb := 0x2680) (tw := 0x0144) (by decide +kernel) win_N0700)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x22A0) (tw := 0x0144) (by decide +kernel) win_N0681)
      (edge_of_node (tb := 0x2282) (tw := 0x0144) (by decide +kernel) win_N0679)
      (edge_of_node (tb := 0x20C8) (tw := 0x0304) (by decide +kernel) win_N0686)
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x2281) (tw := 0x0144) (by decide +kernel) win_N0678))

theorem win_N0046 : WhiteWins 0x0308 0x00C0 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0309) (tw := 0x10C0) (by decide +kernel) win_N0566)
      (edge_of_node (tb := 0x030A) (tw := 0x10C0) (by decide +kernel) win_N0567)
      (edge_of_node (tb := 0x030C) (tw := 0x10C0) (by decide +kernel) win_N0568)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18C0) (tw := 0x0308) (by decide +kernel) win_N0480)
      (edge_of_node (tb := 0x14C0) (tw := 0x0308) (by decide +kernel) win_N0419)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10E0) (tw := 0x0308) (by decide +kernel) win_N0387)
      (edge_of_node (tb := 0x10D0) (tw := 0x0308) (by decide +kernel) win_N0386)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x10C1) (tw := 0x0308) (by decide +kernel) win_N0385))

theorem win_N0047 : WhiteWins 0x0310 0x00C0 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0C88) (tw := 0x0130) (by decide +kernel) win_N0337)
      (edge_of_node (tb := 0x0C84) (tw := 0x0130) (by decide +kernel) win_N0336)
      (edge_of_node (tb := 0x0C82) (tw := 0x0130) (by decide +kernel) win_N0335)
      (edge_of_node (tb := 0x0C81) (tw := 0x0130) (by decide +kernel) win_N0334)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0CC0) (tw := 0x0130) (by decide +kernel) win_N0339)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08E0) (tw := 0x0310) (by decide +kernel) win_N0329)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08C8) (tw := 0x0310) (by decide +kernel) win_N0327)
      (edge_of_node (tb := 0x08C4) (tw := 0x0310) (by decide +kernel) win_N0326)
      (edge_of_node (tb := 0x08C2) (tw := 0x0310) (by decide +kernel) win_N0325)
      (edge_of_node (tb := 0x08C1) (tw := 0x0310) (by decide +kernel) win_N0324))

theorem win_N0048 : WhiteWins 0x0320 0x00C0 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0321) (tw := 0x04C0) (by decide +kernel) win_N0281)
      (edge_of_node (tb := 0x0322) (tw := 0x04C0) (by decide +kernel) win_N0282)
      (edge_of_node (tb := 0x0324) (tw := 0x04C0) (by decide +kernel) win_N0283)
      (edge_of_node (tb := 0x0328) (tw := 0x04C0) (by decide +kernel) win_N0284)
      (edge_of_node (tb := 0x0330) (tw := 0x04C0) (by decide +kernel) win_N0285)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x04D0) (tw := 0x0320) (by decide +kernel) win_N0270)
      (edge_of_node (tb := 0x04C8) (tw := 0x0320) (by decide +kernel) win_N0269)
      (edge_of_node (tb := 0x04C4) (tw := 0x0320) (by decide +kernel) win_N0268)
      (edge_of_node (tb := 0x04C2) (tw := 0x0320) (by decide +kernel) win_N0267)
      (edge_of_node (tb := 0x04C1) (tw := 0x0320) (by decide +kernel) win_N0266))

theorem win_N0049 : WhiteWins 0x0282 0x0101 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0286) (tw := 0x0141) (by decide +kernel) win_N0218)
      (edge_of_node (tb := 0x028A) (tw := 0x0141) (by decide +kernel) win_N0219)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02A2) (tw := 0x0141) (by decide +kernel) win_N0220)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0682) (tw := 0x0141) (by decide +kernel) win_N0249)
      (edge_of_node (tb := 0x0A82) (tw := 0x0141) (by decide +kernel) win_N0311)
      (edge_of_node (tb := 0x1282) (tw := 0x0141) (by decide +kernel) win_N0373)
      (edge_of_node (tb := 0x2282) (tw := 0x0141) (by decide +kernel) win_N0677)
      (edge_of_node (tb := 0x2850) (tw := 0x0205) (by decide +kernel) win_N0739)
      (edge_of_node (tb := 0x1414) (tw := 0x0828) (by decide +kernel) win_N0541))

theorem win_N0050 : WhiteWins 0x0281 0x0140 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x041C) (tw := 0x1820) (by decide +kernel) win_N0658)
      (edge_of_node (tb := 0x041A) (tw := 0x1820) (by decide +kernel) win_N0657)
      (edge_of_node (tb := 0x0419) (tw := 0x1820) (by decide +kernel) win_N0656)
      (edge_of_node (tb := 0x1920) (tw := 0x0418) (by decide +kernel) win_N0505)
      (edge_of_node (tb := 0x1A20) (tw := 0x0418) (by decide +kernel) win_N0511)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0418) (by decide +kernel) win_N0501)
      (edge_of_node (tb := 0x18A0) (tw := 0x0418) (by decide +kernel) win_N0503)
      (edge_of_node (tb := 0x1821) (tw := 0x0418) (by decide +kernel) win_N0497)
      (edge_of_node (tb := 0x1822) (tw := 0x0418) (by decide +kernel) win_N0498)
      (edge_of_node (tb := 0x1824) (tw := 0x0418) (by decide +kernel) win_N0499)
      (edge_illegal (by decide +kernel)))

theorem win_N0051 : WhiteWins 0x0282 0x0140 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0286) (tw := 0x0141) (by decide +kernel) win_N0218)
      (edge_of_node (tb := 0x028A) (tw := 0x0141) (by decide +kernel) win_N0219)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02A2) (tw := 0x0141) (by decide +kernel) win_N0220)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0682) (tw := 0x0141) (by decide +kernel) win_N0249)
      (edge_of_node (tb := 0x0A82) (tw := 0x0141) (by decide +kernel) win_N0311)
      (edge_of_node (tb := 0x1282) (tw := 0x0141) (by decide +kernel) win_N0373)
      (edge_of_node (tb := 0x2282) (tw := 0x0141) (by decide +kernel) win_N0677)
      (edge_of_node (tb := 0x2850) (tw := 0x0205) (by decide +kernel) win_N0739)
      (edge_of_node (tb := 0x1414) (tw := 0x0828) (by decide +kernel) win_N0541))

theorem win_N0052 : WhiteWins 0x0284 0x0140 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2141) (tw := 0x0284) (by decide +kernel) win_N0682)
      (edge_of_node (tb := 0x2150) (tw := 0x0284) (by decide +kernel) win_N0684)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3140) (tw := 0x0284) (by decide +kernel) win_N0789)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x2160) (tw := 0x0284) (by decide +kernel) win_N0685)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2160) (tw := 0x0284) (by decide +kernel) win_N0685)
      (edge_of_node (tb := 0x2150) (tw := 0x0284) (by decide +kernel) win_N0684)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x2141) (tw := 0x0284) (by decide +kernel) win_N0682))

theorem win_N0053 : WhiteWins 0x0288 0x0140 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0289) (tw := 0x1140) (by decide +kernel) win_N0571)
      (edge_of_node (tb := 0x028A) (tw := 0x1140) (by decide +kernel) win_N0572)
      (edge_of_node (tb := 0x028C) (tw := 0x1140) (by decide +kernel) win_N0573)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1940) (tw := 0x0288) (by decide +kernel) win_N0479)
      (edge_of_node (tb := 0x1540) (tw := 0x0288) (by decide +kernel) win_N0418)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1160) (tw := 0x0288) (by decide +kernel) win_N0383)
      (edge_of_node (tb := 0x1150) (tw := 0x0288) (by decide +kernel) win_N0382)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1144) (tw := 0x0288) (by decide +kernel) win_N0380)
      (edge_of_node (tb := 0x1142) (tw := 0x0288) (by decide +kernel) win_N0379)
      (edge_of_node (tb := 0x1141) (tw := 0x0288) (by decide +kernel) win_N0378))

theorem win_N0054 : WhiteWins 0x0290 0x0140 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0291) (tw := 0x0940) (by decide +kernel) win_N0357)
      (edge_of_node (tb := 0x0292) (tw := 0x0940) (by decide +kernel) win_N0358)
      (edge_of_node (tb := 0x0294) (tw := 0x0940) (by decide +kernel) win_N0359)
      (edge_of_node (tb := 0x0298) (tw := 0x0940) (by decide +kernel) win_N0360)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0D40) (tw := 0x0290) (by decide +kernel) win_N0345)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0960) (tw := 0x0290) (by decide +kernel) win_N0320)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x0942) (tw := 0x0290) (by decide +kernel) win_N0319)
      (edge_of_node (tb := 0x0941) (tw := 0x0290) (by decide +kernel) win_N0318))

theorem win_N0055 : WhiteWins 0x02A0 0x0140 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x02A1) (tw := 0x0540) (by decide +kernel) win_N0287)
      (edge_of_node (tb := 0x02A2) (tw := 0x0540) (by decide +kernel) win_N0288)
      (edge_of_node (tb := 0x02A4) (tw := 0x0540) (by decide +kernel) win_N0289)
      (edge_of_node (tb := 0x02A8) (tw := 0x0540) (by decide +kernel) win_N0290)
      (edge_of_node (tb := 0x02B0) (tw := 0x0540) (by decide +kernel) win_N0291)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0550) (tw := 0x02A0) (by decide +kernel) win_N0264)
      (edge_of_node (tb := 0x0548) (tw := 0x02A0) (by decide +kernel) win_N0263)
      (edge_of_node (tb := 0x0544) (tw := 0x02A0) (by decide +kernel) win_N0262)
      (edge_of_node (tb := 0x0542) (tw := 0x02A0) (by decide +kernel) win_N0261)
      (edge_of_node (tb := 0x0541) (tw := 0x02A0) (by decide +kernel) win_N0260))

theorem win_N0056 : WhiteWins 0x0141 0x0280 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x082C) (tw := 0x1410) (by decide +kernel) win_N0631)
      (edge_of_node (tb := 0x082A) (tw := 0x1410) (by decide +kernel) win_N0630)
      (edge_of_node (tb := 0x0829) (tw := 0x1410) (by decide +kernel) win_N0629)
      (edge_of_node (tb := 0x1510) (tw := 0x0828) (by decide +kernel) win_N0546)
      (edge_of_node (tb := 0x1610) (tw := 0x0828) (by decide +kernel) win_N0548)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1450) (tw := 0x0828) (by decide +kernel) win_N0542)
      (edge_of_node (tb := 0x1490) (tw := 0x0828) (by decide +kernel) win_N0543)
      (edge_of_node (tb := 0x1411) (tw := 0x0828) (by decide +kernel) win_N0539)
      (edge_of_node (tb := 0x1412) (tw := 0x0828) (by decide +kernel) win_N0540)
      (edge_of_node (tb := 0x1414) (tw := 0x0828) (by decide +kernel) win_N0541)
      (edge_illegal (by decide +kernel)))

theorem win_N0057 : WhiteWins 0x0142 0x0280 :=
  node_of_edges' (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0143) (tw := 0x0284) (by decide +kernel) win_N0221)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0152) (tw := 0x0284) (by decide +kernel) win_N0223)
      (edge_of_node (tb := 0x0162) (tw := 0x0284) (by decide +kernel) win_N0225)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0542) (tw := 0x0284) (by decide +kernel) win_N0258)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x1142) (tw := 0x0284) (by decide +kernel) win_N0377)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x2850) (tw := 0x0284) (by decide +kernel) win_N0743)
      (edge_of_node (tb := 0x1824) (tw := 0x0412) (by decide +kernel) win_N0496))

theorem win_N0058 : WhiteWins 0x0144 0x0280 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0305) (tw := 0x20C0) (by decide +kernel) win_N0838)
      (edge_of_node (tb := 0x28C0) (tw := 0x0304) (by decide +kernel) win_N0745)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20C8) (tw := 0x0304) (by decide +kernel) win_N0686)
      (edge_of_node (tb := 0x2A80) (tw := 0x0144) (by decide +kernel) win_N0738)
      (edge_of_node (tb := 0x2680) (tw := 0x0144) (by decide +kernel) win_N0700)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x22A0) (tw := 0x0144) (by decide +kernel) win_N0681)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x2288) (tw := 0x0144) (by decide +kernel) win_N0680)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2282) (tw := 0x0144) (by decide +kernel) win_N0679)
      (edge_of_node (tb := 0x2281) (tw := 0x0144) (by decide +kernel) win_N0678))

theorem win_N0059 : WhiteWins 0x0148 0x0280 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0149) (tw := 0x1280) (by decide +kernel) win_N0574)
      (edge_of_node (tb := 0x014A) (tw := 0x1280) (by decide +kernel) win_N0575)
      (edge_of_node (tb := 0x014C) (tw := 0x1280) (by decide +kernel) win_N0576)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0148) (by decide +kernel) win_N0472)
      (edge_of_node (tb := 0x1680) (tw := 0x0148) (by decide +kernel) win_N0410)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x12A0) (tw := 0x0148) (by decide +kernel) win_N0376)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1282) (tw := 0x0148) (by decide +kernel) win_N0375)
      (edge_of_node (tb := 0x1281) (tw := 0x0148) (by decide +kernel) win_N0374))

theorem win_N0060 : WhiteWins 0x0150 0x0280 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0154) (tw := 0x0281) (by decide +kernel) win_N0222)
      (edge_of_node (tb := 0x0158) (tw := 0x0281) (by decide +kernel) win_N0224)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0170) (tw := 0x0281) (by decide +kernel) win_N0226)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0550) (tw := 0x0281) (by decide +kernel) win_N0259)
      (edge_of_node (tb := 0x0950) (tw := 0x0281) (by decide +kernel) win_N0317)
      (edge_of_node (tb := 0x1150) (tw := 0x0281) (by decide +kernel) win_N0381)
      (edge_of_node (tb := 0x0512) (tw := 0x1820) (by decide +kernel) win_N0660)
      (edge_of_node (tb := 0x0514) (tw := 0x1820) (by decide +kernel) win_N0661)
      (edge_of_node (tb := 0x18A0) (tw := 0x0418) (by decide +kernel) win_N0503))

theorem win_N0061 : WhiteWins 0x0160 0x0280 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0161) (tw := 0x0680) (by decide +kernel) win_N0292)
      (edge_of_node (tb := 0x0162) (tw := 0x0680) (by decide +kernel) win_N0293)
      (edge_of_node (tb := 0x0164) (tw := 0x0680) (by decide +kernel) win_N0294)
      (edge_of_node (tb := 0x0168) (tw := 0x0680) (by decide +kernel) win_N0295)
      (edge_of_node (tb := 0x0170) (tw := 0x0680) (by decide +kernel) win_N0296)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0690) (tw := 0x0160) (by decide +kernel) win_N0254)
      (edge_of_node (tb := 0x0688) (tw := 0x0160) (by decide +kernel) win_N0253)
      (edge_of_node (tb := 0x0684) (tw := 0x0160) (by decide +kernel) win_N0252)
      (edge_of_node (tb := 0x0682) (tw := 0x0160) (by decide +kernel) win_N0251)
      (edge_of_node (tb := 0x0681) (tw := 0x0160) (by decide +kernel) win_N0250))

theorem win_N0062 : WhiteWins 0x00C1 0x0300 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x003C) (tw := 0x1C00) (by decide +kernel) win_N0665)
      (edge_of_node (tb := 0x003A) (tw := 0x1C00) (by decide +kernel) win_N0664)
      (edge_of_node (tb := 0x0039) (tw := 0x1C00) (by decide +kernel) win_N0663)
      (edge_of_node (tb := 0x1D00) (tw := 0x0038) (by decide +kernel) win_N0486)
      (edge_of_node (tb := 0x1E00) (tw := 0x0038) (by decide +kernel) win_N0491)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C40) (tw := 0x0038) (by decide +kernel) win_N0484)
      (edge_of_node (tb := 0x1C80) (tw := 0x0038) (by decide +kernel) win_N0485)
      (edge_of_node (tb := 0x1C01) (tw := 0x0038) (by decide +kernel) win_N0481)
      (edge_of_node (tb := 0x1C02) (tw := 0x0038) (by decide +kernel) win_N0482)
      (edge_of_node (tb := 0x1C04) (tw := 0x0038) (by decide +kernel) win_N0483)
      (edge_illegal (by decide +kernel)))

theorem win_N0063 : WhiteWins 0x00C2 0x0300 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2211) (tw := 0x0844) (by decide +kernel) win_N0768)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2310) (tw := 0x0844) (by decide +kernel) win_N0770)
      (edge_of_node (tb := 0x3210) (tw := 0x0844) (by decide +kernel) win_N0811)
      (edge_of_node (tb := 0x2D00) (tw := 0x0034) (by decide +kernel) win_N0750)
      (edge_of_node (tb := 0x2E00) (tw := 0x0034) (by decide +kernel) win_N0754)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C40) (tw := 0x0034) (by decide +kernel) win_N0748)
      (edge_of_node (tb := 0x2C80) (tw := 0x0034) (by decide +kernel) win_N0749)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C08) (tw := 0x0034) (by decide +kernel) win_N0747))

theorem win_N0064 : WhiteWins 0x00C4 0x0300 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2301) (tw := 0x00C4) (by decide +kernel) win_N0673)
      (edge_of_node (tb := 0x2310) (tw := 0x00C4) (by decide +kernel) win_N0675)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3300) (tw := 0x00C4) (by decide +kernel) win_N0787)
      (edge_of_node (tb := 0x2302) (tw := 0x00C4) (by decide +kernel) win_N0674)
      (edge_of_node (tb := 0x2320) (tw := 0x00C4) (by decide +kernel) win_N0676)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2320) (tw := 0x00C4) (by decide +kernel) win_N0676)
      (edge_of_node (tb := 0x2310) (tw := 0x00C4) (by decide +kernel) win_N0675)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2302) (tw := 0x00C4) (by decide +kernel) win_N0674)
      (edge_of_node (tb := 0x2301) (tw := 0x00C4) (by decide +kernel) win_N0673))

theorem win_N0065 : WhiteWins 0x00C8 0x0300 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00C9) (tw := 0x1300) (by decide +kernel) win_N0579)
      (edge_of_node (tb := 0x00CA) (tw := 0x1300) (by decide +kernel) win_N0580)
      (edge_of_node (tb := 0x00CC) (tw := 0x1300) (by decide +kernel) win_N0581)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1B00) (tw := 0x00C8) (by decide +kernel) win_N0470)
      (edge_of_node (tb := 0x1700) (tw := 0x00C8) (by decide +kernel) win_N0408)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1320) (tw := 0x00C8) (by decide +kernel) win_N0372)
      (edge_of_node (tb := 0x1310) (tw := 0x00C8) (by decide +kernel) win_N0371)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1304) (tw := 0x00C8) (by decide +kernel) win_N0370)
      (edge_of_node (tb := 0x1302) (tw := 0x00C8) (by decide +kernel) win_N0369)
      (edge_of_node (tb := 0x1301) (tw := 0x00C8) (by decide +kernel) win_N0368))

theorem win_N0066 : WhiteWins 0x00D0 0x0300 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00D1) (tw := 0x0B00) (by decide +kernel) win_N0361)
      (edge_of_node (tb := 0x00D2) (tw := 0x0B00) (by decide +kernel) win_N0362)
      (edge_of_node (tb := 0x00D4) (tw := 0x0B00) (by decide +kernel) win_N0363)
      (edge_of_node (tb := 0x00D8) (tw := 0x0B00) (by decide +kernel) win_N0364)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0F00) (tw := 0x00B0) (by decide +kernel) win_N0340)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B20) (tw := 0x00D0) (by decide +kernel) win_N0310)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B08) (tw := 0x00D0) (by decide +kernel) win_N0309)
      (edge_of_node (tb := 0x0B04) (tw := 0x00D0) (by decide +kernel) win_N0308)
      (edge_of_node (tb := 0x0B02) (tw := 0x00D0) (by decide +kernel) win_N0307)
      (edge_of_node (tb := 0x0B01) (tw := 0x00D0) (by decide +kernel) win_N0306))

theorem win_N0067 : WhiteWins 0x00E0 0x0300 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00E1) (tw := 0x0700) (by decide +kernel) win_N0297)
      (edge_of_node (tb := 0x00E2) (tw := 0x0700) (by decide +kernel) win_N0298)
      (edge_of_node (tb := 0x00E4) (tw := 0x0700) (by decide +kernel) win_N0299)
      (edge_of_node (tb := 0x00E8) (tw := 0x0700) (by decide +kernel) win_N0300)
      (edge_of_node (tb := 0x00F0) (tw := 0x0700) (by decide +kernel) win_N0301)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0710) (tw := 0x00E0) (by decide +kernel) win_N0247)
      (edge_of_node (tb := 0x0708) (tw := 0x00E0) (by decide +kernel) win_N0246)
      (edge_of_node (tb := 0x0704) (tw := 0x00E0) (by decide +kernel) win_N0245)
      (edge_of_node (tb := 0x0702) (tw := 0x00E0) (by decide +kernel) win_N0244)
      (edge_of_node (tb := 0x0701) (tw := 0x00E0) (by decide +kernel) win_N0243))

theorem win_N0068 : WhiteWins 0x0502 0x0084 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0503) (tw := 0x0284) (by decide +kernel) win_N0255)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0512) (tw := 0x0284) (by decide +kernel) win_N0256)
      (edge_of_node (tb := 0x0522) (tw := 0x0284) (by decide +kernel) win_N0257)
      (edge_of_node (tb := 0x0542) (tw := 0x0284) (by decide +kernel) win_N0258)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0D02) (tw := 0x0284) (by decide +kernel) win_N0344)
      (edge_of_node (tb := 0x1502) (tw := 0x0284) (by decide +kernel) win_N0417)
      (edge_of_node (tb := 0x2502) (tw := 0x0284) (by decide +kernel) win_N0701)
      (edge_of_node (tb := 0x2830) (tw := 0x0284) (by decide +kernel) win_N0742)
      (edge_of_node (tb := 0x1A04) (tw := 0x0412) (by decide +kernel) win_N0510))

theorem win_N0069 : WhiteWins 0x0501 0x00A0 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0A0C) (tw := 0x1050) (by decide +kernel) win_N0621)
      (edge_of_node (tb := 0x0A0A) (tw := 0x1050) (by decide +kernel) win_N0620)
      (edge_of_node (tb := 0x0A09) (tw := 0x1050) (by decide +kernel) win_N0619)
      (edge_of_node (tb := 0x1150) (tw := 0x0A08) (by decide +kernel) win_N0538)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1450) (tw := 0x0A08) (by decide +kernel) win_N0550)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1070) (tw := 0x0A08) (by decide +kernel) win_N0535)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10D0) (tw := 0x0A08) (by decide +kernel) win_N0536)
      (edge_of_node (tb := 0x1051) (tw := 0x0A08) (by decide +kernel) win_N0532)
      (edge_of_node (tb := 0x1052) (tw := 0x0A08) (by decide +kernel) win_N0533)
      (edge_of_node (tb := 0x1054) (tw := 0x0A08) (by decide +kernel) win_N0534)
      (edge_illegal (by decide +kernel)))

theorem win_N0070 : WhiteWins 0x0502 0x00A0 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0503) (tw := 0x00B0) (by decide +kernel) win_N0232)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0506) (tw := 0x00B0) (by decide +kernel) win_N0233)
      (edge_of_node (tb := 0x050A) (tw := 0x00B0) (by decide +kernel) win_N0234)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0542) (tw := 0x00B0) (by decide +kernel) win_N0236)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0702) (tw := 0x00B0) (by decide +kernel) win_N0242)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B04) (tw := 0x00D0) (by decide +kernel) win_N0308)
      (edge_of_node (tb := 0x1502) (tw := 0x00B0) (by decide +kernel) win_N0394)
      (edge_of_node (tb := 0x2502) (tw := 0x00B0) (by decide +kernel) win_N0693)
      (edge_of_node (tb := 0x2A04) (tw := 0x00D0) (by decide +kernel) win_N0735)
      (edge_of_node (tb := 0x1A04) (tw := 0x00D0) (by decide +kernel) win_N0467))

theorem win_N0071 : WhiteWins 0x0504 0x00A0 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0505) (tw := 0x20A0) (by decide +kernel) win_N0839)
      (edge_of_node (tb := 0x28A0) (tw := 0x0504) (by decide +kernel) win_N0760)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20A8) (tw := 0x0504) (by decide +kernel) win_N0712)
      (edge_of_node (tb := 0x28A0) (tw := 0x0504) (by decide +kernel) win_N0760)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20E0) (tw := 0x0504) (by decide +kernel) win_N0714)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20E0) (tw := 0x0504) (by decide +kernel) win_N0714)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20A2) (tw := 0x0504) (by decide +kernel) win_N0711)
      (edge_of_node (tb := 0x20A8) (tw := 0x0504) (by decide +kernel) win_N0712)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20A2) (tw := 0x0504) (by decide +kernel) win_N0711)
      (edge_of_node (tb := 0x20A1) (tw := 0x0504) (by decide +kernel) win_N0710))

theorem win_N0072 : WhiteWins 0x0508 0x00A0 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0509) (tw := 0x10A0) (by decide +kernel) win_N0584)
      (edge_of_node (tb := 0x050A) (tw := 0x10A0) (by decide +kernel) win_N0585)
      (edge_of_node (tb := 0x050C) (tw := 0x10A0) (by decide +kernel) win_N0586)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0508) (by decide +kernel) win_N0509)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x12A0) (tw := 0x0508) (by decide +kernel) win_N0446)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10E0) (tw := 0x0508) (by decide +kernel) win_N0437)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10B0) (tw := 0x0508) (by decide +kernel) win_N0435)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10A2) (tw := 0x0508) (by decide +kernel) win_N0434)
      (edge_of_node (tb := 0x10A1) (tw := 0x0508) (by decide +kernel) win_N0433))

theorem win_N0073 : WhiteWins 0x0510 0x00A0 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0514) (tw := 0x00A1) (by decide +kernel) win_N0230)
      (edge_of_node (tb := 0x0518) (tw := 0x00A1) (by decide +kernel) win_N0231)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0550) (tw := 0x00A1) (by decide +kernel) win_N0235)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0710) (tw := 0x00A1) (by decide +kernel) win_N0241)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B80) (tw := 0x0058) (by decide +kernel) win_N0303)
      (edge_of_node (tb := 0x1510) (tw := 0x00A1) (by decide +kernel) win_N0392)
      (edge_of_node (tb := 0x0152) (tw := 0x1A00) (by decide +kernel) win_N0654)
      (edge_of_node (tb := 0x0154) (tw := 0x1A00) (by decide +kernel) win_N0655)
      (edge_of_node (tb := 0x1A80) (tw := 0x0058) (by decide +kernel) win_N0466))

theorem win_N0074 : WhiteWins 0x0540 0x00A0 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0541) (tw := 0x02A0) (by decide +kernel) win_N0260)
      (edge_of_node (tb := 0x0542) (tw := 0x02A0) (by decide +kernel) win_N0261)
      (edge_of_node (tb := 0x0544) (tw := 0x02A0) (by decide +kernel) win_N0262)
      (edge_of_node (tb := 0x0548) (tw := 0x02A0) (by decide +kernel) win_N0263)
      (edge_of_node (tb := 0x0550) (tw := 0x02A0) (by decide +kernel) win_N0264)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02B0) (tw := 0x0540) (by decide +kernel) win_N0291)
      (edge_of_node (tb := 0x02A8) (tw := 0x0540) (by decide +kernel) win_N0290)
      (edge_of_node (tb := 0x02A4) (tw := 0x0540) (by decide +kernel) win_N0289)
      (edge_of_node (tb := 0x02A2) (tw := 0x0540) (by decide +kernel) win_N0288)
      (edge_of_node (tb := 0x02A1) (tw := 0x0540) (by decide +kernel) win_N0287))

theorem win_N0075 : WhiteWins 0x0482 0x0101 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0486) (tw := 0x0121) (by decide +kernel) win_N0237)
      (edge_of_node (tb := 0x048A) (tw := 0x0121) (by decide +kernel) win_N0238)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x04C2) (tw := 0x0121) (by decide +kernel) win_N0239)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0682) (tw := 0x0121) (by decide +kernel) win_N0248)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C82) (tw := 0x0121) (by decide +kernel) win_N0330)
      (edge_of_node (tb := 0x1482) (tw := 0x0121) (by decide +kernel) win_N0396)
      (edge_of_node (tb := 0x2490) (tw := 0x0025) (by decide +kernel) win_N0687)
      (edge_of_node (tb := 0x2C10) (tw := 0x0025) (by decide +kernel) win_N0746)
      (edge_of_node (tb := 0x1214) (tw := 0x0848) (by decide +kernel) win_N0526))

theorem win_N0076 : WhiteWins 0x0481 0x0120 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x021C) (tw := 0x1840) (by decide +kernel) win_N0644)
      (edge_of_node (tb := 0x021A) (tw := 0x1840) (by decide +kernel) win_N0643)
      (edge_of_node (tb := 0x0219) (tw := 0x1840) (by decide +kernel) win_N0642)
      (edge_of_node (tb := 0x1940) (tw := 0x0218) (by decide +kernel) win_N0478)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C40) (tw := 0x0218) (by decide +kernel) win_N0494)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1860) (tw := 0x0218) (by decide +kernel) win_N0476)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18C0) (tw := 0x0218) (by decide +kernel) win_N0477)
      (edge_of_node (tb := 0x1841) (tw := 0x0218) (by decide +kernel) win_N0474)
      (edge_of_node (tb := 0x1842) (tw := 0x0218) (by decide +kernel) win_N0475)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel)))

end Weak4
