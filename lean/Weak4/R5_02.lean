/-
Weak4.R5_02 -- rank 5 전개 노드 43개 (N0077 .. N0121).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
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

theorem win_N0077 : WhiteWins 0x0482 0x0120 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0078 : WhiteWins 0x0484 0x0120 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2501) (tw := 0x00A4) (by decide +kernel) win_N0690)
      (edge_of_node (tb := 0x2510) (tw := 0x00A4) (by decide +kernel) win_N0692)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3500) (tw := 0x00A4) (by decide +kernel) win_N0790)
      (edge_of_node (tb := 0x2502) (tw := 0x00A4) (by decide +kernel) win_N0691)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2700) (tw := 0x00A4) (by decide +kernel) win_N0699)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2540) (tw := 0x00A4) (by decide +kernel) win_N0694)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0484) (by decide +kernel) win_N0708)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2122) (tw := 0x0484) (by decide +kernel) win_N0707)
      (edge_of_node (tb := 0x2121) (tw := 0x0484) (by decide +kernel) win_N0706))

theorem win_N0079 : WhiteWins 0x0488 0x0120 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0489) (tw := 0x1120) (by decide +kernel) win_N0589)
      (edge_of_node (tb := 0x048A) (tw := 0x1120) (by decide +kernel) win_N0590)
      (edge_of_node (tb := 0x048C) (tw := 0x1120) (by decide +kernel) win_N0591)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0488) (by decide +kernel) win_N0507)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1320) (tw := 0x0488) (by decide +kernel) win_N0444)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1160) (tw := 0x0488) (by decide +kernel) win_N0429)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1130) (tw := 0x0488) (by decide +kernel) win_N0427)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1124) (tw := 0x0488) (by decide +kernel) win_N0426)
      (edge_of_node (tb := 0x1122) (tw := 0x0488) (by decide +kernel) win_N0425)
      (edge_of_node (tb := 0x1121) (tw := 0x0488) (by decide +kernel) win_N0424))

theorem win_N0080 : WhiteWins 0x0490 0x0120 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0298) (tw := 0x0940) (by decide +kernel) win_N0360)
      (edge_of_node (tb := 0x0294) (tw := 0x0940) (by decide +kernel) win_N0359)
      (edge_of_node (tb := 0x0292) (tw := 0x0940) (by decide +kernel) win_N0358)
      (edge_of_node (tb := 0x0291) (tw := 0x0940) (by decide +kernel) win_N0357)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0D40) (tw := 0x0290) (by decide +kernel) win_N0345)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0960) (tw := 0x0290) (by decide +kernel) win_N0320)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0941) (tw := 0x0290) (by decide +kernel) win_N0318)
      (edge_of_node (tb := 0x0942) (tw := 0x0290) (by decide +kernel) win_N0319)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel)))

theorem win_N0081 : WhiteWins 0x04C0 0x0120 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x04C1) (tw := 0x0320) (by decide +kernel) win_N0266)
      (edge_of_node (tb := 0x04C2) (tw := 0x0320) (by decide +kernel) win_N0267)
      (edge_of_node (tb := 0x04C4) (tw := 0x0320) (by decide +kernel) win_N0268)
      (edge_of_node (tb := 0x04C8) (tw := 0x0320) (by decide +kernel) win_N0269)
      (edge_of_node (tb := 0x04D0) (tw := 0x0320) (by decide +kernel) win_N0270)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0330) (tw := 0x04C0) (by decide +kernel) win_N0285)
      (edge_of_node (tb := 0x0328) (tw := 0x04C0) (by decide +kernel) win_N0284)
      (edge_of_node (tb := 0x0324) (tw := 0x04C0) (by decide +kernel) win_N0283)
      (edge_of_node (tb := 0x0322) (tw := 0x04C0) (by decide +kernel) win_N0282)
      (edge_of_node (tb := 0x0321) (tw := 0x04C0) (by decide +kernel) win_N0281))

theorem win_N0082 : WhiteWins 0x0601 0x0060 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x0228) (by decide +kernel) win_N0416)
      (edge_of_node (tb := 0x1450) (tw := 0x0228) (by decide +kernel) win_N0414)
      (edge_of_node (tb := 0x1441) (tw := 0x0228) (by decide +kernel) win_N0411)
      (edge_of_node (tb := 0x1160) (tw := 0x0608) (by decide +kernel) win_N0450)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1442) (tw := 0x0228) (by decide +kernel) win_N0412)
      (edge_of_node (tb := 0x1070) (tw := 0x0608) (by decide +kernel) win_N0449)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1444) (tw := 0x0228) (by decide +kernel) win_N0413)
      (edge_of_node (tb := 0x1061) (tw := 0x0608) (by decide +kernel) win_N0447)
      (edge_of_node (tb := 0x1062) (tw := 0x0608) (by decide +kernel) win_N0448)
      (edge_of_node (tb := 0x14C0) (tw := 0x0228) (by decide +kernel) win_N0415)
      (edge_illegal (by decide +kernel)))

theorem win_N0083 : WhiteWins 0x0602 0x0060 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x02A8) (tw := 0x0540) (by decide +kernel) win_N0290)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0550) (tw := 0x02A0) (by decide +kernel) win_N0264)
      (edge_of_node (tb := 0x0541) (tw := 0x02A0) (by decide +kernel) win_N0260)
      (edge_of_node (tb := 0x02A4) (tw := 0x0540) (by decide +kernel) win_N0289)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0542) (tw := 0x02A0) (by decide +kernel) win_N0261)
      (edge_of_node (tb := 0x02A2) (tw := 0x0540) (by decide +kernel) win_N0288)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0544) (tw := 0x02A0) (by decide +kernel) win_N0262)
      (edge_of_node (tb := 0x02A1) (tw := 0x0540) (by decide +kernel) win_N0287)
      (edge_of_node (tb := 0x02B0) (tw := 0x0540) (by decide +kernel) win_N0291)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0548) (tw := 0x02A0) (by decide +kernel) win_N0263))

theorem win_N0084 : WhiteWins 0x0610 0x0060 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0688) (tw := 0x0160) (by decide +kernel) win_N0253)
      (edge_of_node (tb := 0x0684) (tw := 0x0160) (by decide +kernel) win_N0252)
      (edge_of_node (tb := 0x0682) (tw := 0x0160) (by decide +kernel) win_N0251)
      (edge_of_node (tb := 0x0681) (tw := 0x0160) (by decide +kernel) win_N0250)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0690) (tw := 0x0160) (by decide +kernel) win_N0254)
      (edge_of_node (tb := 0x0170) (tw := 0x0680) (by decide +kernel) win_N0296)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0161) (tw := 0x0680) (by decide +kernel) win_N0292)
      (edge_of_node (tb := 0x0162) (tw := 0x0680) (by decide +kernel) win_N0293)
      (edge_of_node (tb := 0x0164) (tw := 0x0680) (by decide +kernel) win_N0294)
      (edge_of_node (tb := 0x0168) (tw := 0x0680) (by decide +kernel) win_N0295))

theorem win_N0085 : WhiteWins 0x0700 0x0060 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0701) (tw := 0x00E0) (by decide +kernel) win_N0243)
      (edge_of_node (tb := 0x0702) (tw := 0x00E0) (by decide +kernel) win_N0244)
      (edge_of_node (tb := 0x0704) (tw := 0x00E0) (by decide +kernel) win_N0245)
      (edge_of_node (tb := 0x0708) (tw := 0x00E0) (by decide +kernel) win_N0246)
      (edge_of_node (tb := 0x0710) (tw := 0x00E0) (by decide +kernel) win_N0247)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00F0) (tw := 0x0700) (by decide +kernel) win_N0301)
      (edge_of_node (tb := 0x00E8) (tw := 0x0700) (by decide +kernel) win_N0300)
      (edge_of_node (tb := 0x00E4) (tw := 0x0700) (by decide +kernel) win_N0299)
      (edge_of_node (tb := 0x00E2) (tw := 0x0700) (by decide +kernel) win_N0298)
      (edge_of_node (tb := 0x00E1) (tw := 0x0700) (by decide +kernel) win_N0297))

theorem win_N0086 : WhiteWins 0x0700 0x00A0 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0701) (tw := 0x00E0) (by decide +kernel) win_N0243)
      (edge_of_node (tb := 0x0702) (tw := 0x00E0) (by decide +kernel) win_N0244)
      (edge_of_node (tb := 0x0704) (tw := 0x00E0) (by decide +kernel) win_N0245)
      (edge_of_node (tb := 0x0708) (tw := 0x00E0) (by decide +kernel) win_N0246)
      (edge_of_node (tb := 0x0710) (tw := 0x00E0) (by decide +kernel) win_N0247)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00F0) (tw := 0x0700) (by decide +kernel) win_N0301)
      (edge_of_node (tb := 0x00E8) (tw := 0x0700) (by decide +kernel) win_N0300)
      (edge_of_node (tb := 0x00E4) (tw := 0x0700) (by decide +kernel) win_N0299)
      (edge_of_node (tb := 0x00E2) (tw := 0x0700) (by decide +kernel) win_N0298)
      (edge_of_node (tb := 0x00E1) (tw := 0x0700) (by decide +kernel) win_N0297))

theorem win_N0087 : WhiteWins 0x0680 0x0120 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0681) (tw := 0x0160) (by decide +kernel) win_N0250)
      (edge_of_node (tb := 0x0682) (tw := 0x0160) (by decide +kernel) win_N0251)
      (edge_of_node (tb := 0x0684) (tw := 0x0160) (by decide +kernel) win_N0252)
      (edge_of_node (tb := 0x0688) (tw := 0x0160) (by decide +kernel) win_N0253)
      (edge_of_node (tb := 0x0690) (tw := 0x0160) (by decide +kernel) win_N0254)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0170) (tw := 0x0680) (by decide +kernel) win_N0296)
      (edge_of_node (tb := 0x0168) (tw := 0x0680) (by decide +kernel) win_N0295)
      (edge_of_node (tb := 0x0164) (tw := 0x0680) (by decide +kernel) win_N0294)
      (edge_of_node (tb := 0x0162) (tw := 0x0680) (by decide +kernel) win_N0293)
      (edge_of_node (tb := 0x0161) (tw := 0x0680) (by decide +kernel) win_N0292))

theorem win_N0088 : WhiteWins 0x0448 0x0220 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1601) (tw := 0x0068) (by decide +kernel) win_N0401)
      (edge_of_node (tb := 0x1610) (tw := 0x0068) (by decide +kernel) win_N0404)
      (edge_of_node (tb := 0x1700) (tw := 0x0068) (by decide +kernel) win_N0406)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1602) (tw := 0x0068) (by decide +kernel) win_N0402)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1320) (tw := 0x0448) (by decide +kernel) win_N0441)
      (edge_of_node (tb := 0x1604) (tw := 0x0068) (by decide +kernel) win_N0403)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1230) (tw := 0x0448) (by decide +kernel) win_N0440)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0068) (by decide +kernel) win_N0405)
      (edge_of_node (tb := 0x1222) (tw := 0x0448) (by decide +kernel) win_N0439)
      (edge_of_node (tb := 0x1221) (tw := 0x0448) (by decide +kernel) win_N0438))

theorem win_N0089 : WhiteWins 0x04C0 0x0220 :=
  node_of_edges' (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x04C1) (tw := 0x0320) (by decide +kernel) win_N0266)
      (edge_of_node (tb := 0x04C2) (tw := 0x0320) (by decide +kernel) win_N0267)
      (edge_of_node (tb := 0x04C4) (tw := 0x0320) (by decide +kernel) win_N0268)
      (edge_of_node (tb := 0x04C8) (tw := 0x0320) (by decide +kernel) win_N0269)
      (edge_of_node (tb := 0x04D0) (tw := 0x0320) (by decide +kernel) win_N0270)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0330) (tw := 0x04C0) (by decide +kernel) win_N0285)
      (edge_of_node (tb := 0x0328) (tw := 0x04C0) (by decide +kernel) win_N0284)
      (edge_of_node (tb := 0x0324) (tw := 0x04C0) (by decide +kernel) win_N0283)
      (edge_of_node (tb := 0x0322) (tw := 0x04C0) (by decide +kernel) win_N0282)
      (edge_of_node (tb := 0x0321) (tw := 0x04C0) (by decide +kernel) win_N0281))

theorem win_N0090 : WhiteWins 0x0121 0x0480 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x084C) (tw := 0x1210) (by decide +kernel) win_N0624)
      (edge_of_node (tb := 0x084A) (tw := 0x1210) (by decide +kernel) win_N0623)
      (edge_of_node (tb := 0x0849) (tw := 0x1210) (by decide +kernel) win_N0622)
      (edge_of_node (tb := 0x1310) (tw := 0x0848) (by decide +kernel) win_N0530)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1610) (tw := 0x0848) (by decide +kernel) win_N0549)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1230) (tw := 0x0848) (by decide +kernel) win_N0527)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1211) (tw := 0x0848) (by decide +kernel) win_N0524)
      (edge_of_node (tb := 0x1212) (tw := 0x0848) (by decide +kernel) win_N0525)
      (edge_of_node (tb := 0x1214) (tw := 0x0848) (by decide +kernel) win_N0526)
      (edge_illegal (by decide +kernel)))

theorem win_N0091 : WhiteWins 0x0122 0x0480 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3210) (tw := 0x0844) (by decide +kernel) win_N0811)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C80) (tw := 0x0034) (by decide +kernel) win_N0749)
      (edge_of_node (tb := 0x2C08) (tw := 0x0034) (by decide +kernel) win_N0747)
      (edge_of_node (tb := 0x2310) (tw := 0x0844) (by decide +kernel) win_N0770)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C40) (tw := 0x0034) (by decide +kernel) win_N0748)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2E00) (tw := 0x0034) (by decide +kernel) win_N0754)
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x2211) (tw := 0x0844) (by decide +kernel) win_N0768)
      (edge_of_node (tb := 0x2D00) (tw := 0x0034) (by decide +kernel) win_N0750)
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel)))

theorem win_N0092 : WhiteWins 0x0124 0x0480 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0125) (tw := 0x2480) (by decide +kernel) win_N0840)
      (edge_of_node (tb := 0x2C80) (tw := 0x0124) (by decide +kernel) win_N0752)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2488) (tw := 0x0124) (by decide +kernel) win_N0697)
      (edge_of_node (tb := 0x2C80) (tw := 0x0124) (by decide +kernel) win_N0752)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x24C0) (tw := 0x0124) (by decide +kernel) win_N0698)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x24C0) (tw := 0x0124) (by decide +kernel) win_N0698)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2482) (tw := 0x0124) (by decide +kernel) win_N0696)
      (edge_of_node (tb := 0x2488) (tw := 0x0124) (by decide +kernel) win_N0697)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2482) (tw := 0x0124) (by decide +kernel) win_N0696)
      (edge_of_node (tb := 0x2481) (tw := 0x0124) (by decide +kernel) win_N0695))

theorem win_N0093 : WhiteWins 0x0128 0x0480 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0129) (tw := 0x1480) (by decide +kernel) win_N0592)
      (edge_of_node (tb := 0x012A) (tw := 0x1480) (by decide +kernel) win_N0593)
      (edge_of_node (tb := 0x012C) (tw := 0x1480) (by decide +kernel) win_N0594)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C80) (tw := 0x0128) (by decide +kernel) win_N0490)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1680) (tw := 0x0128) (by decide +kernel) win_N0409)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x14C0) (tw := 0x0128) (by decide +kernel) win_N0400)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1490) (tw := 0x0128) (by decide +kernel) win_N0399)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1482) (tw := 0x0128) (by decide +kernel) win_N0398)
      (edge_of_node (tb := 0x1481) (tw := 0x0128) (by decide +kernel) win_N0397))

theorem win_N0094 : WhiteWins 0x0130 0x0480 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x08C8) (tw := 0x0310) (by decide +kernel) win_N0327)
      (edge_of_node (tb := 0x08C4) (tw := 0x0310) (by decide +kernel) win_N0326)
      (edge_of_node (tb := 0x08C2) (tw := 0x0310) (by decide +kernel) win_N0325)
      (edge_of_node (tb := 0x08C1) (tw := 0x0310) (by decide +kernel) win_N0324)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08E0) (tw := 0x0310) (by decide +kernel) win_N0329)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0CC0) (tw := 0x0130) (by decide +kernel) win_N0339)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C88) (tw := 0x0130) (by decide +kernel) win_N0337)
      (edge_of_node (tb := 0x0C84) (tw := 0x0130) (by decide +kernel) win_N0336)
      (edge_of_node (tb := 0x0C82) (tw := 0x0130) (by decide +kernel) win_N0335)
      (edge_of_node (tb := 0x0C81) (tw := 0x0130) (by decide +kernel) win_N0334))

theorem win_N0095 : WhiteWins 0x00A1 0x0500 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x005C) (tw := 0x1A00) (by decide +kernel) win_N0651)
      (edge_of_node (tb := 0x005A) (tw := 0x1A00) (by decide +kernel) win_N0650)
      (edge_of_node (tb := 0x0059) (tw := 0x1A00) (by decide +kernel) win_N0649)
      (edge_of_node (tb := 0x1B00) (tw := 0x0058) (by decide +kernel) win_N0468)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1E00) (tw := 0x0058) (by decide +kernel) win_N0492)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A20) (tw := 0x0058) (by decide +kernel) win_N0465)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0058) (by decide +kernel) win_N0466)
      (edge_of_node (tb := 0x1A01) (tw := 0x0058) (by decide +kernel) win_N0462)
      (edge_of_node (tb := 0x1A02) (tw := 0x0058) (by decide +kernel) win_N0463)
      (edge_of_node (tb := 0x1A04) (tw := 0x0058) (by decide +kernel) win_N0464)
      (edge_illegal (by decide +kernel)))

theorem win_N0096 : WhiteWins 0x00A2 0x0500 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2031) (tw := 0x0C04) (by decide +kernel) win_N0772)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0C04) (by decide +kernel) win_N0773)
      (edge_of_node (tb := 0x3030) (tw := 0x0C04) (by decide +kernel) win_N0813)
      (edge_of_node (tb := 0x2B00) (tw := 0x0054) (by decide +kernel) win_N0736)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2E00) (tw := 0x0054) (by decide +kernel) win_N0755)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A20) (tw := 0x0054) (by decide +kernel) win_N0732)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A80) (tw := 0x0054) (by decide +kernel) win_N0733)
      (edge_of_node (tb := 0x2A01) (tw := 0x0054) (by decide +kernel) win_N0729)
      (edge_of_node (tb := 0x2A02) (tw := 0x0054) (by decide +kernel) win_N0730)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A08) (tw := 0x0054) (by decide +kernel) win_N0731))

theorem win_N0097 : WhiteWins 0x00A4 0x0500 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2121) (tw := 0x0484) (by decide +kernel) win_N0706)
      (edge_of_node (tb := 0x2130) (tw := 0x0484) (by decide +kernel) win_N0708)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3500) (tw := 0x00A4) (by decide +kernel) win_N0790)
      (edge_of_node (tb := 0x2122) (tw := 0x0484) (by decide +kernel) win_N0707)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2700) (tw := 0x00A4) (by decide +kernel) win_N0699)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2540) (tw := 0x00A4) (by decide +kernel) win_N0694)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2510) (tw := 0x00A4) (by decide +kernel) win_N0692)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2502) (tw := 0x00A4) (by decide +kernel) win_N0691)
      (edge_of_node (tb := 0x2501) (tw := 0x00A4) (by decide +kernel) win_N0690))

theorem win_N0098 : WhiteWins 0x00A8 0x0500 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00A9) (tw := 0x1500) (by decide +kernel) win_N0597)
      (edge_of_node (tb := 0x00AA) (tw := 0x1500) (by decide +kernel) win_N0598)
      (edge_of_node (tb := 0x00AC) (tw := 0x1500) (by decide +kernel) win_N0599)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1D00) (tw := 0x00A8) (by decide +kernel) win_N0488)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1700) (tw := 0x00A8) (by decide +kernel) win_N0407)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1540) (tw := 0x00A8) (by decide +kernel) win_N0395)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1510) (tw := 0x00A8) (by decide +kernel) win_N0393)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1504) (tw := 0x00A8) (by decide +kernel) win_N0391)
      (edge_of_node (tb := 0x1502) (tw := 0x00A8) (by decide +kernel) win_N0390)
      (edge_of_node (tb := 0x1501) (tw := 0x00A8) (by decide +kernel) win_N0389))

theorem win_N0099 : WhiteWins 0x00B0 0x0500 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00D8) (tw := 0x0B00) (by decide +kernel) win_N0364)
      (edge_of_node (tb := 0x00D4) (tw := 0x0B00) (by decide +kernel) win_N0363)
      (edge_of_node (tb := 0x00D2) (tw := 0x0B00) (by decide +kernel) win_N0362)
      (edge_of_node (tb := 0x00D1) (tw := 0x0B00) (by decide +kernel) win_N0361)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0F00) (tw := 0x00B0) (by decide +kernel) win_N0340)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B20) (tw := 0x00D0) (by decide +kernel) win_N0310)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B01) (tw := 0x00D0) (by decide +kernel) win_N0306)
      (edge_of_node (tb := 0x0B02) (tw := 0x00D0) (by decide +kernel) win_N0307)
      (edge_of_node (tb := 0x0B04) (tw := 0x00D0) (by decide +kernel) win_N0308)
      (edge_of_node (tb := 0x0B08) (tw := 0x00D0) (by decide +kernel) win_N0309))

theorem win_N0100 : WhiteWins 0x0904 0x0012 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B04) (tw := 0x0092) (by decide +kernel) win_N0304)
      (edge_of_node (tb := 0x0B02) (tw := 0x0094) (by decide +kernel) win_N0305)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1904) (tw := 0x0092) (by decide +kernel) win_N0451)
      (edge_of_node (tb := 0x2904) (tw := 0x0092) (by decide +kernel) win_N0717)
      (edge_of_node (tb := 0x2902) (tw := 0x0094) (by decide +kernel) win_N0718)
      (edge_of_node (tb := 0x1902) (tw := 0x0094) (by decide +kernel) win_N0452))

theorem win_N0103 : WhiteWins 0x0920 0x0090 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x0942) (tw := 0x0290) (by decide +kernel) win_N0319)
      (edge_of_node (tb := 0x0941) (tw := 0x0290) (by decide +kernel) win_N0318)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0960) (tw := 0x0290) (by decide +kernel) win_N0320)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0D40) (tw := 0x0290) (by decide +kernel) win_N0345)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0291) (tw := 0x0940) (by decide +kernel) win_N0357)
      (edge_of_node (tb := 0x0292) (tw := 0x0940) (by decide +kernel) win_N0358)
      (edge_of_node (tb := 0x0294) (tw := 0x0940) (by decide +kernel) win_N0359)
      (edge_of_node (tb := 0x0298) (tw := 0x0940) (by decide +kernel) win_N0360))

theorem win_N0104 : WhiteWins 0x0882 0x0101 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0116) (tw := 0x2808) (by decide +kernel) win_N0855)
      (edge_of_node (tb := 0x0115) (tw := 0x2808) (by decide +kernel) win_N0854)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A80) (tw := 0x1014) (by decide +kernel) win_N0832)
      (edge_of_node (tb := 0x2C80) (tw := 0x1014) (by decide +kernel) win_N0835)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x28A0) (tw := 0x1014) (by decide +kernel) win_N0827)
      (edge_of_node (tb := 0x28C0) (tw := 0x1014) (by decide +kernel) win_N0828)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2881) (tw := 0x1014) (by decide +kernel) win_N0824)
      (edge_of_node (tb := 0x2882) (tw := 0x1014) (by decide +kernel) win_N0825)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2888) (tw := 0x1014) (by decide +kernel) win_N0826))

theorem win_N0105 : WhiteWins 0x0881 0x0108 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x011C) (tw := 0x1801) (by decide +kernel) win_N0632)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0198) (tw := 0x1801) (by decide +kernel) win_N0635)
      (edge_of_node (tb := 0x0158) (tw := 0x1801) (by decide +kernel) win_N0634)
      (edge_of_node (tb := 0x0138) (tw := 0x1801) (by decide +kernel) win_N0633)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0518) (tw := 0x1801) (by decide +kernel) win_N0659)
      (edge_of_node (tb := 0x0318) (tw := 0x1801) (by decide +kernel) win_N0645)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8118) (tw := 0x1081) (by decide +kernel) win_N0917)
      (edge_of_node (tb := 0x4118) (tw := 0x1801) (by decide +kernel) win_N0881)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel)))

theorem win_N0106 : WhiteWins 0x0882 0x0108 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x011C) (tw := 0x2801) (by decide +kernel) win_N0853)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0194) (tw := 0x2801) (by decide +kernel) win_N0856)
      (edge_of_node (tb := 0x0C06) (tw := 0x2018) (by decide +kernel) win_N0852)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0A06) (tw := 0x2018) (by decide +kernel) win_N0851)
      (edge_of_node (tb := 0x0826) (tw := 0x2018) (by decide +kernel) win_N0842)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1806) (tw := 0x2018) (by decide +kernel) win_N0860)
      (edge_of_node (tb := 0x0906) (tw := 0x2018) (by decide +kernel) win_N0844)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0807) (tw := 0x2018) (by decide +kernel) win_N0841))

theorem win_N0107 : WhiteWins 0x0890 0x0108 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0891) (tw := 0x1108) (by decide +kernel) win_N0611)
      (edge_of_node (tb := 0x0892) (tw := 0x1108) (by decide +kernel) win_N0612)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08B0) (tw := 0x1108) (by decide +kernel) win_N0616)
      (edge_of_node (tb := 0x08D0) (tw := 0x1108) (by decide +kernel) win_N0617)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0950) (tw := 0x1088) (by decide +kernel) win_N0610)
      (edge_of_node (tb := 0x0930) (tw := 0x1088) (by decide +kernel) win_N0609)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0914) (tw := 0x1088) (by decide +kernel) win_N0608)
      (edge_of_node (tb := 0x0912) (tw := 0x1088) (by decide +kernel) win_N0607)
      (edge_of_node (tb := 0x0911) (tw := 0x1088) (by decide +kernel) win_N0606))

theorem win_N0108 : WhiteWins 0x08A0 0x0108 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x08A1) (tw := 0x0508) (by decide +kernel) win_N0348)
      (edge_of_node (tb := 0x08A2) (tw := 0x0508) (by decide +kernel) win_N0349)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08B0) (tw := 0x0508) (by decide +kernel) win_N0350)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08E0) (tw := 0x0508) (by decide +kernel) win_N0351)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0AA0) (tw := 0x0508) (by decide +kernel) win_N0352)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18A0) (tw := 0x0508) (by decide +kernel) win_N0509)
      (edge_of_node (tb := 0x0514) (tw := 0x10A0) (by decide +kernel) win_N0588)
      (edge_of_node (tb := 0x0512) (tw := 0x10A0) (by decide +kernel) win_N0587)
      (edge_of_node (tb := 0x1150) (tw := 0x0A01) (by decide +kernel) win_N0537))

theorem win_N0109 : WhiteWins 0x08C0 0x0108 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x08C1) (tw := 0x0308) (by decide +kernel) win_N0322)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08D0) (tw := 0x0308) (by decide +kernel) win_N0323)
      (edge_of_node (tb := 0x08E0) (tw := 0x0308) (by decide +kernel) win_N0328)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0CC0) (tw := 0x0308) (by decide +kernel) win_N0346)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x18C0) (tw := 0x0308) (by decide +kernel) win_N0480)
      (edge_of_node (tb := 0x0314) (tw := 0x10C0) (by decide +kernel) win_N0570)
      (edge_of_node (tb := 0x0312) (tw := 0x10C0) (by decide +kernel) win_N0569)
      (edge_of_node (tb := 0x1130) (tw := 0x0C01) (by decide +kernel) win_N0556))

theorem win_N0110 : WhiteWins 0x0B00 0x0090 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0B01) (tw := 0x00D0) (by decide +kernel) win_N0306)
      (edge_of_node (tb := 0x0B02) (tw := 0x00D0) (by decide +kernel) win_N0307)
      (edge_of_node (tb := 0x0B04) (tw := 0x00D0) (by decide +kernel) win_N0308)
      (edge_of_node (tb := 0x0B08) (tw := 0x00D0) (by decide +kernel) win_N0309)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B20) (tw := 0x00D0) (by decide +kernel) win_N0310)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0F00) (tw := 0x00B0) (by decide +kernel) win_N0340)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00D8) (tw := 0x0B00) (by decide +kernel) win_N0364)
      (edge_of_node (tb := 0x00D4) (tw := 0x0B00) (by decide +kernel) win_N0363)
      (edge_of_node (tb := 0x00D2) (tw := 0x0B00) (by decide +kernel) win_N0362)
      (edge_of_node (tb := 0x00D1) (tw := 0x0B00) (by decide +kernel) win_N0361))

theorem win_N0111 : WhiteWins 0x0A80 0x0108 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0A81) (tw := 0x0148) (by decide +kernel) win_N0312)
      (edge_of_node (tb := 0x0A82) (tw := 0x0148) (by decide +kernel) win_N0313)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0A90) (tw := 0x0148) (by decide +kernel) win_N0314)
      (edge_of_node (tb := 0x0AA0) (tw := 0x0148) (by decide +kernel) win_N0315)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0E80) (tw := 0x0148) (by decide +kernel) win_N0342)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1A80) (tw := 0x0148) (by decide +kernel) win_N0472)
      (edge_of_node (tb := 0x0154) (tw := 0x1280) (by decide +kernel) win_N0578)
      (edge_of_node (tb := 0x0152) (tw := 0x1280) (by decide +kernel) win_N0577)
      (edge_of_node (tb := 0x1510) (tw := 0x0821) (by decide +kernel) win_N0545))

theorem win_N0112 : WhiteWins 0x0C80 0x0108 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0C81) (tw := 0x0128) (by decide +kernel) win_N0331)
      (edge_of_node (tb := 0x0C82) (tw := 0x0128) (by decide +kernel) win_N0332)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C90) (tw := 0x0128) (by decide +kernel) win_N0333)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0CC0) (tw := 0x0128) (by decide +kernel) win_N0338)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0E80) (tw := 0x0128) (by decide +kernel) win_N0341)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1C80) (tw := 0x0128) (by decide +kernel) win_N0490)
      (edge_of_node (tb := 0x0134) (tw := 0x1480) (by decide +kernel) win_N0596)
      (edge_of_node (tb := 0x0132) (tw := 0x1480) (by decide +kernel) win_N0595)
      (edge_of_node (tb := 0x1310) (tw := 0x0841) (by decide +kernel) win_N0529))

theorem win_N0113 : WhiteWins 0x0091 0x0900 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x009C) (tw := 0x1900) (by decide +kernel) win_N0641)
      (edge_of_node (tb := 0x009A) (tw := 0x1900) (by decide +kernel) win_N0640)
      (edge_of_node (tb := 0x0099) (tw := 0x1900) (by decide +kernel) win_N0639)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1B00) (tw := 0x0098) (by decide +kernel) win_N0469)
      (edge_of_node (tb := 0x1D00) (tw := 0x0098) (by decide +kernel) win_N0487)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1920) (tw := 0x0098) (by decide +kernel) win_N0456)
      (edge_of_node (tb := 0x1940) (tw := 0x0098) (by decide +kernel) win_N0457)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1901) (tw := 0x0098) (by decide +kernel) win_N0453)
      (edge_of_node (tb := 0x1902) (tw := 0x0098) (by decide +kernel) win_N0454)
      (edge_of_node (tb := 0x1904) (tw := 0x0098) (by decide +kernel) win_N0455)
      (edge_illegal (by decide +kernel)))

theorem win_N0114 : WhiteWins 0x0092 0x0900 :=
  node_of_edges' (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0093) (tw := 0x0904) (by decide +kernel) win_N0353)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00B2) (tw := 0x0904) (by decide +kernel) win_N0354)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0292) (tw := 0x0904) (by decide +kernel) win_N0356)
      (edge_of_node (tb := 0x0294) (tw := 0x0902) (by decide +kernel) win_N0355)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1092) (tw := 0x0904) (by decide +kernel) win_N0523)
      (edge_of_node (tb := 0x2092) (tw := 0x0904) (by decide +kernel) win_N0767)
      (edge_of_node (tb := 0x2094) (tw := 0x0902) (by decide +kernel) win_N0766)
      (edge_of_node (tb := 0x1094) (tw := 0x0902) (by decide +kernel) win_N0522))

theorem win_N0115 : WhiteWins 0x1102 0x0084 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x1142) (tw := 0x0094) (by decide +kernel) win_N0365)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1302) (tw := 0x0094) (by decide +kernel) win_N0367)
      (edge_of_node (tb := 0x1502) (tw := 0x0094) (by decide +kernel) win_N0388)
      (edge_of_node (tb := 0x1902) (tw := 0x0094) (by decide +kernel) win_N0452)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3102) (tw := 0x0094) (by decide +kernel) win_N0778)
      (edge_of_node (tb := 0x081C) (tw := 0x2102) (by decide +kernel) win_N0845)
      (edge_of_node (tb := 0x4089) (tw := 0x2900) (by decide +kernel) win_N0883))

theorem win_N0116 : WhiteWins 0x1101 0x0088 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x880C) (tw := 0x1011) (by decide +kernel) win_N0930)
      (edge_of_node (tb := 0x880A) (tw := 0x1011) (by decide +kernel) win_N0929)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8888) (tw := 0x1011) (by decide +kernel) win_N0931)
      (edge_of_node (tb := 0x8488) (tw := 0x1101) (by decide +kernel) win_N0927)
      (edge_of_node (tb := 0x8288) (tw := 0x1101) (by decide +kernel) win_N0924)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80C8) (tw := 0x1101) (by decide +kernel) win_N0922)
      (edge_of_node (tb := 0x80A8) (tw := 0x1101) (by decide +kernel) win_N0921)
      (edge_of_node (tb := 0x8098) (tw := 0x1101) (by decide +kernel) win_N0920)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x808C) (tw := 0x1101) (by decide +kernel) win_N0919)
      (edge_of_node (tb := 0x808A) (tw := 0x1101) (by decide +kernel) win_N0918)
      (edge_illegal (by decide +kernel)))

theorem win_N0117 : WhiteWins 0x1102 0x0088 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1103) (tw := 0x0488) (by decide +kernel) win_N0420)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1106) (tw := 0x0488) (by decide +kernel) win_N0421)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1112) (tw := 0x0488) (by decide +kernel) win_N0422)
      (edge_of_node (tb := 0x1122) (tw := 0x0488) (by decide +kernel) win_N0425)
      (edge_of_node (tb := 0x1142) (tw := 0x0488) (by decide +kernel) win_N0428)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1302) (tw := 0x0488) (by decide +kernel) win_N0443)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1902) (tw := 0x0488) (by decide +kernel) win_N0506)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3102) (tw := 0x0488) (by decide +kernel) win_N0792)
      (edge_of_node (tb := 0x3810) (tw := 0x002C) (by decide +kernel) win_N0794)
      (edge_of_node (tb := 0x3801) (tw := 0x002C) (by decide +kernel) win_N0793))

theorem win_N0118 : WhiteWins 0x1104 0x0088 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1105) (tw := 0x2088) (by decide +kernel) win_N0859)
      (edge_of_node (tb := 0x3880) (tw := 0x010C) (by decide +kernel) win_N0798)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2888) (tw := 0x1104) (by decide +kernel) win_N0829)
      (edge_of_node (tb := 0x3480) (tw := 0x010C) (by decide +kernel) win_N0791)
      (edge_of_node (tb := 0x30C0) (tw := 0x010C) (by decide +kernel) win_N0785)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3280) (tw := 0x010C) (by decide +kernel) win_N0788)
      (edge_of_node (tb := 0x30A0) (tw := 0x010C) (by decide +kernel) win_N0784)
      (edge_of_node (tb := 0x3082) (tw := 0x010C) (by decide +kernel) win_N0782)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3090) (tw := 0x010C) (by decide +kernel) win_N0783)
      (edge_of_node (tb := 0x3081) (tw := 0x010C) (by decide +kernel) win_N0781))

theorem win_N0119 : WhiteWins 0x1110 0x0088 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1111) (tw := 0x0888) (by decide +kernel) win_N0517)
      (edge_of_node (tb := 0x1112) (tw := 0x0888) (by decide +kernel) win_N0518)
      (edge_of_node (tb := 0x1114) (tw := 0x0888) (by decide +kernel) win_N0519)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1130) (tw := 0x0888) (by decide +kernel) win_N0520)
      (edge_of_node (tb := 0x1150) (tw := 0x0888) (by decide +kernel) win_N0521)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1310) (tw := 0x0888) (by decide +kernel) win_N0531)
      (edge_of_node (tb := 0x1510) (tw := 0x0888) (by decide +kernel) win_N0547)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x088C) (tw := 0x1110) (by decide +kernel) win_N0615)
      (edge_of_node (tb := 0x088A) (tw := 0x1110) (by decide +kernel) win_N0614)
      (edge_of_node (tb := 0x0889) (tw := 0x1110) (by decide +kernel) win_N0613))

theorem win_N0120 : WhiteWins 0x1120 0x0088 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0121 : WhiteWins 0x1140 0x0088 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

end Weak4
