/-
Weak4.R5_04 -- rank 5 전개 노드 42개 (N0170 .. N0215).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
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

theorem win_N0170 : WhiteWins 0x1014 0x0808 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1015) (tw := 0x2808) (by decide +kernel) win_N0861)
      (edge_of_node (tb := 0x1016) (tw := 0x2808) (by decide +kernel) win_N0862)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C08) (tw := 0x1014) (by decide +kernel) win_N0833)
      (edge_of_node (tb := 0x2A08) (tw := 0x1014) (by decide +kernel) win_N0830)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2888) (tw := 0x1014) (by decide +kernel) win_N0826)
      (edge_of_node (tb := 0x2848) (tw := 0x1014) (by decide +kernel) win_N0821)
      (edge_of_node (tb := 0x2828) (tw := 0x1014) (by decide +kernel) win_N0819)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x280A) (tw := 0x1014) (by decide +kernel) win_N0816)
      (edge_of_node (tb := 0x2809) (tw := 0x1014) (by decide +kernel) win_N0815))

theorem win_N0171 : WhiteWins 0x1030 0x0808 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0172 : WhiteWins 0x1050 0x0808 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0174 : WhiteWins 0x1110 0x0801 :=
  node_of_edges' (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1114) (tw := 0x0809) (by decide +kernel) win_N0513)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1130) (tw := 0x0809) (by decide +kernel) win_N0514)
      (edge_of_node (tb := 0x1150) (tw := 0x0809) (by decide +kernel) win_N0515)
      (edge_of_node (tb := 0x1190) (tw := 0x0809) (by decide +kernel) win_N0516)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1310) (tw := 0x0809) (by decide +kernel) win_N0528)
      (edge_of_node (tb := 0x1510) (tw := 0x0809) (by decide +kernel) win_N0544)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3110) (tw := 0x0809) (by decide +kernel) win_N0808)
      (edge_of_node (tb := 0x5110) (tw := 0x0809) (by decide +kernel) win_N0877)
      (edge_of_node (tb := 0x9880) (tw := 0x0109) (by decide +kernel) win_N0916))

theorem win_N0175 : WhiteWins 0x1110 0x0808 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0176 : WhiteWins 0x1210 0x0808 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0177 : WhiteWins 0x1410 0x0808 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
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

theorem win_N0178 : WhiteWins 0x0109 0x1080 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB010) (tw := 0x0809) (by decide +kernel) win_N0935)
      (edge_of_node (tb := 0xB080) (tw := 0x0109) (by decide +kernel) win_N0933)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9880) (tw := 0x0109) (by decide +kernel) win_N0916)
      (edge_of_node (tb := 0x9480) (tw := 0x0109) (by decide +kernel) win_N0911)
      (edge_of_node (tb := 0x9280) (tw := 0x0109) (by decide +kernel) win_N0902)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x90C0) (tw := 0x0109) (by decide +kernel) win_N0894)
      (edge_of_node (tb := 0x90A0) (tw := 0x0109) (by decide +kernel) win_N0893)
      (edge_of_node (tb := 0x9090) (tw := 0x0109) (by decide +kernel) win_N0892)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9082) (tw := 0x0109) (by decide +kernel) win_N0891)
      (edge_illegal (by decide +kernel)))

theorem win_N0179 : WhiteWins 0x010A 0x1080 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1015) (tw := 0x2808) (by decide +kernel) win_N0861)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2888) (tw := 0x1014) (by decide +kernel) win_N0826)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1016) (tw := 0x2808) (by decide +kernel) win_N0862)
      (edge_of_node (tb := 0x2C08) (tw := 0x1014) (by decide +kernel) win_N0833)
      (edge_of_node (tb := 0x2848) (tw := 0x1014) (by decide +kernel) win_N0821)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A08) (tw := 0x1014) (by decide +kernel) win_N0830)
      (edge_of_node (tb := 0x2828) (tw := 0x1014) (by decide +kernel) win_N0819)
      (edge_of_node (tb := 0x280A) (tw := 0x1014) (by decide +kernel) win_N0816)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2809) (tw := 0x1014) (by decide +kernel) win_N0815))

theorem win_N0180 : WhiteWins 0x010C 0x1080 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1105) (tw := 0x2088) (by decide +kernel) win_N0859)
      (edge_of_node (tb := 0x2888) (tw := 0x1104) (by decide +kernel) win_N0829)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3880) (tw := 0x010C) (by decide +kernel) win_N0798)
      (edge_of_node (tb := 0x3480) (tw := 0x010C) (by decide +kernel) win_N0791)
      (edge_of_node (tb := 0x3280) (tw := 0x010C) (by decide +kernel) win_N0788)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x30C0) (tw := 0x010C) (by decide +kernel) win_N0785)
      (edge_of_node (tb := 0x30A0) (tw := 0x010C) (by decide +kernel) win_N0784)
      (edge_of_node (tb := 0x3090) (tw := 0x010C) (by decide +kernel) win_N0783)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3082) (tw := 0x010C) (by decide +kernel) win_N0782)
      (edge_of_node (tb := 0x3081) (tw := 0x010C) (by decide +kernel) win_N0781))

theorem win_N0181 : WhiteWins 0x0112 0x1080 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3110) (tw := 0x0805) (by decide +kernel) win_N0807)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0116) (tw := 0x2808) (by decide +kernel) win_N0855)
      (edge_of_node (tb := 0x1016) (tw := 0x2808) (by decide +kernel) win_N0862)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2310) (tw := 0x0805) (by decide +kernel) win_N0769)
      (edge_of_node (tb := 0x2510) (tw := 0x0805) (by decide +kernel) win_N0771)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0805) (by decide +kernel) win_N0763)
      (edge_of_node (tb := 0x2150) (tw := 0x0805) (by decide +kernel) win_N0764)
      (edge_of_node (tb := 0x2190) (tw := 0x0805) (by decide +kernel) win_N0765)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2118) (tw := 0x0805) (by decide +kernel) win_N0762))

theorem win_N0182 : WhiteWins 0x0114 0x1080 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x011C) (tw := 0x1081) (by decide +kernel) win_N0560)
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x0154) (tw := 0x1081) (by decide +kernel) win_N0562)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0314) (tw := 0x1081) (by decide +kernel) win_N0564)
      (edge_of_node (tb := 0x0514) (tw := 0x1081) (by decide +kernel) win_N0582)
      (edge_of_node (tb := 0x0914) (tw := 0x1081) (by decide +kernel) win_N0604)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0906) (tw := 0x2009) (by decide +kernel) win_N0843)
      (edge_of_node (tb := 0x4118) (tw := 0x1801) (by decide +kernel) win_N0881))

theorem win_N0183 : WhiteWins 0x0089 0x1100 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB800) (tw := 0x0019) (by decide +kernel) win_N0934)
      (edge_of_node (tb := 0xB100) (tw := 0x0089) (by decide +kernel) win_N0932)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9900) (tw := 0x0019) (by decide +kernel) win_N0915)
      (edge_of_node (tb := 0x9500) (tw := 0x0089) (by decide +kernel) win_N0910)
      (edge_of_node (tb := 0x9300) (tw := 0x0089) (by decide +kernel) win_N0901)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9140) (tw := 0x0089) (by decide +kernel) win_N0890)
      (edge_of_node (tb := 0x9120) (tw := 0x0089) (by decide +kernel) win_N0889)
      (edge_of_node (tb := 0x9110) (tw := 0x0089) (by decide +kernel) win_N0888)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9104) (tw := 0x0089) (by decide +kernel) win_N0887)
      (edge_of_node (tb := 0x9102) (tw := 0x0089) (by decide +kernel) win_N0886)
      (edge_illegal (by decide +kernel)))

theorem win_N0184 : WhiteWins 0x008A 0x1100 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3011) (tw := 0x080C) (by decide +kernel) win_N0802)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3110) (tw := 0x080C) (by decide +kernel) win_N0809)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3012) (tw := 0x080C) (by decide +kernel) win_N0803)
      (edge_of_node (tb := 0x3030) (tw := 0x080C) (by decide +kernel) win_N0804)
      (edge_of_node (tb := 0x3210) (tw := 0x080C) (by decide +kernel) win_N0810)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3050) (tw := 0x080C) (by decide +kernel) win_N0805)
      (edge_of_node (tb := 0x3410) (tw := 0x080C) (by decide +kernel) win_N0812)
      (edge_of_node (tb := 0x080E) (tw := 0x3010) (by decide +kernel) win_N0864)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3090) (tw := 0x080C) (by decide +kernel) win_N0806)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x080D) (tw := 0x3010) (by decide +kernel) win_N0863))

theorem win_N0185 : WhiteWins 0x008C 0x1100 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3101) (tw := 0x008C) (by decide +kernel) win_N0774)
      (edge_of_node (tb := 0x3110) (tw := 0x008C) (by decide +kernel) win_N0777)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3102) (tw := 0x008C) (by decide +kernel) win_N0775)
      (edge_of_node (tb := 0x3120) (tw := 0x008C) (by decide +kernel) win_N0779)
      (edge_of_node (tb := 0x3300) (tw := 0x008C) (by decide +kernel) win_N0786)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3140) (tw := 0x008C) (by decide +kernel) win_N0780)
      (edge_of_node (tb := 0x3120) (tw := 0x008C) (by decide +kernel) win_N0779)
      (edge_of_node (tb := 0x3110) (tw := 0x008C) (by decide +kernel) win_N0777)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3102) (tw := 0x008C) (by decide +kernel) win_N0775)
      (edge_of_node (tb := 0x3101) (tw := 0x008C) (by decide +kernel) win_N0774))

theorem win_N0186 : WhiteWins 0x0809 0x1010 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB080) (tw := 0x0109) (by decide +kernel) win_N0933)
      (edge_of_node (tb := 0xB010) (tw := 0x0809) (by decide +kernel) win_N0935)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9280) (tw := 0x0109) (by decide +kernel) win_N0902)
      (edge_of_node (tb := 0x9480) (tw := 0x0109) (by decide +kernel) win_N0911)
      (edge_of_node (tb := 0x9880) (tw := 0x0109) (by decide +kernel) win_N0916)
      (edge_of_node (tb := 0x9090) (tw := 0x0109) (by decide +kernel) win_N0892)
      (edge_of_node (tb := 0x90A0) (tw := 0x0109) (by decide +kernel) win_N0893)
      (edge_of_node (tb := 0x90C0) (tw := 0x0109) (by decide +kernel) win_N0894)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9082) (tw := 0x0109) (by decide +kernel) win_N0891)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel)))

theorem win_N0187 : WhiteWins 0x080A 0x1010 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x5011) (tw := 0x080A) (by decide +kernel) win_N0873)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5110) (tw := 0x080A) (by decide +kernel) win_N0878)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5030) (tw := 0x080A) (by decide +kernel) win_N0875)
      (edge_of_node (tb := 0x5210) (tw := 0x080A) (by decide +kernel) win_N0879)
      (edge_of_node (tb := 0x5110) (tw := 0x080A) (by decide +kernel) win_N0878)
      (edge_of_node (tb := 0x5014) (tw := 0x080A) (by decide +kernel) win_N0874)
      (edge_of_node (tb := 0x5050) (tw := 0x080A) (by decide +kernel) win_N0876)
      (edge_of_node (tb := 0x5030) (tw := 0x080A) (by decide +kernel) win_N0875)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5014) (tw := 0x080A) (by decide +kernel) win_N0874)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5011) (tw := 0x080A) (by decide +kernel) win_N0873))

theorem win_N0188 : WhiteWins 0x080C 0x1010 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x080D) (tw := 0x3010) (by decide +kernel) win_N0863)
      (edge_of_node (tb := 0x080E) (tw := 0x3010) (by decide +kernel) win_N0864)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3410) (tw := 0x080C) (by decide +kernel) win_N0812)
      (edge_of_node (tb := 0x3210) (tw := 0x080C) (by decide +kernel) win_N0810)
      (edge_of_node (tb := 0x3110) (tw := 0x080C) (by decide +kernel) win_N0809)
      (edge_of_node (tb := 0x3090) (tw := 0x080C) (by decide +kernel) win_N0806)
      (edge_of_node (tb := 0x3050) (tw := 0x080C) (by decide +kernel) win_N0805)
      (edge_of_node (tb := 0x3030) (tw := 0x080C) (by decide +kernel) win_N0804)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3012) (tw := 0x080C) (by decide +kernel) win_N0803)
      (edge_of_node (tb := 0x3011) (tw := 0x080C) (by decide +kernel) win_N0802))

theorem win_N0189 : WhiteWins 0x0019 0x1800 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB100) (tw := 0x0089) (by decide +kernel) win_N0932)
      (edge_of_node (tb := 0xB800) (tw := 0x0019) (by decide +kernel) win_N0934)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9300) (tw := 0x0089) (by decide +kernel) win_N0901)
      (edge_of_node (tb := 0x9500) (tw := 0x0089) (by decide +kernel) win_N0910)
      (edge_of_node (tb := 0x9900) (tw := 0x0019) (by decide +kernel) win_N0915)
      (edge_of_node (tb := 0x9110) (tw := 0x0089) (by decide +kernel) win_N0888)
      (edge_of_node (tb := 0x9120) (tw := 0x0089) (by decide +kernel) win_N0889)
      (edge_of_node (tb := 0x9140) (tw := 0x0089) (by decide +kernel) win_N0890)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9102) (tw := 0x0089) (by decide +kernel) win_N0886)
      (edge_of_node (tb := 0x9104) (tw := 0x0089) (by decide +kernel) win_N0887)
      (edge_illegal (by decide +kernel)))

theorem win_N0190 : WhiteWins 0x001A 0x1800 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1013) (tw := 0x4808) (by decide +kernel) win_N0884)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x4888) (tw := 0x1012) (by decide +kernel) win_N0880)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5C00) (tw := 0x001A) (by decide +kernel) win_N0872)
      (edge_of_node (tb := 0x5A00) (tw := 0x001A) (by decide +kernel) win_N0871)
      (edge_of_node (tb := 0x5900) (tw := 0x001A) (by decide +kernel) win_N0870)
      (edge_of_node (tb := 0x5880) (tw := 0x001A) (by decide +kernel) win_N0868)
      (edge_of_node (tb := 0x5840) (tw := 0x001A) (by decide +kernel) win_N0867)
      (edge_of_node (tb := 0x5820) (tw := 0x001A) (by decide +kernel) win_N0866)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5804) (tw := 0x001A) (by decide +kernel) win_N0865)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel)))

theorem win_N0191 : WhiteWins 0x001C 0x1800 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x001D) (tw := 0x1A00) (by decide +kernel) win_N0646)
      (edge_of_node (tb := 0x001E) (tw := 0x1A00) (by decide +kernel) win_N0647)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x003C) (tw := 0x1A00) (by decide +kernel) win_N0648)
      (edge_of_node (tb := 0x005C) (tw := 0x1A00) (by decide +kernel) win_N0651)
      (edge_of_node (tb := 0x009C) (tw := 0x1A00) (by decide +kernel) win_N0652)
      (edge_of_node (tb := 0x011C) (tw := 0x1A00) (by decide +kernel) win_N0653)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x041C) (tw := 0x1A00) (by decide +kernel) win_N0662)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3804) (tw := 0x0058) (by decide +kernel) win_N0797)
      (edge_of_node (tb := 0x3802) (tw := 0x0058) (by decide +kernel) win_N0796)
      (edge_of_node (tb := 0x3801) (tw := 0x0058) (by decide +kernel) win_N0795))

theorem win_N0192 : WhiteWins 0x2090 0x0005 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2098) (tw := 0x0405) (by decide +kernel) win_N0702)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20B0) (tw := 0x0405) (by decide +kernel) win_N0703)
      (edge_of_node (tb := 0x20D0) (tw := 0x0405) (by decide +kernel) win_N0704)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2190) (tw := 0x0405) (by decide +kernel) win_N0705)
      (edge_of_node (tb := 0x20C2) (tw := 0x0501) (by decide +kernel) win_N0713)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2890) (tw := 0x0405) (by decide +kernel) win_N0758)
      (edge_of_node (tb := 0x208A) (tw := 0x0501) (by decide +kernel) win_N0709)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2882) (tw := 0x0501) (by decide +kernel) win_N0759)
      (edge_of_node (tb := 0x280A) (tw := 0x1050) (by decide +kernel) win_N0823))

theorem win_N0193 : WhiteWins 0x2101 0x0084 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5900) (tw := 0x001A) (by decide +kernel) win_N0870)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x4888) (tw := 0x1012) (by decide +kernel) win_N0880)
      (edge_of_node (tb := 0x5A00) (tw := 0x001A) (by decide +kernel) win_N0871)
      (edge_of_node (tb := 0x5820) (tw := 0x001A) (by decide +kernel) win_N0866)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5C00) (tw := 0x001A) (by decide +kernel) win_N0872)
      (edge_of_node (tb := 0x5840) (tw := 0x001A) (by decide +kernel) win_N0867)
      (edge_of_node (tb := 0x5804) (tw := 0x001A) (by decide +kernel) win_N0865)
      (edge_of_node (tb := 0x1013) (tw := 0x4808) (by decide +kernel) win_N0884)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5880) (tw := 0x001A) (by decide +kernel) win_N0868)
      (edge_illegal (by decide +kernel)))

theorem win_N0194 : WhiteWins 0x2102 0x0084 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x2142) (tw := 0x0094) (by decide +kernel) win_N0668)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2302) (tw := 0x0094) (by decide +kernel) win_N0672)
      (edge_of_node (tb := 0x2502) (tw := 0x0094) (by decide +kernel) win_N0689)
      (edge_of_node (tb := 0x2902) (tw := 0x0094) (by decide +kernel) win_N0718)
      (edge_of_node (tb := 0x3102) (tw := 0x0094) (by decide +kernel) win_N0778)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0894) (tw := 0x2102) (by decide +kernel) win_N0848)
      (edge_of_node (tb := 0x5804) (tw := 0x0092) (by decide +kernel) win_N0869))

theorem win_N0195 : WhiteWins 0x2110 0x0084 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0085) (by decide +kernel) win_N0666)
      (edge_of_node (tb := 0x2150) (tw := 0x0085) (by decide +kernel) win_N0667)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2310) (tw := 0x0085) (by decide +kernel) win_N0671)
      (edge_of_node (tb := 0x2510) (tw := 0x0085) (by decide +kernel) win_N0688)
      (edge_of_node (tb := 0x2910) (tw := 0x0085) (by decide +kernel) win_N0716)
      (edge_of_node (tb := 0x3110) (tw := 0x0085) (by decide +kernel) win_N0776)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0886) (tw := 0x2101) (by decide +kernel) win_N0847)
      (edge_of_node (tb := 0x5880) (tw := 0x001A) (by decide +kernel) win_N0868))

theorem win_N0196 : WhiteWins 0x2120 0x0084 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2121) (tw := 0x0484) (by decide +kernel) win_N0706)
      (edge_of_node (tb := 0x2122) (tw := 0x0484) (by decide +kernel) win_N0707)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2130) (tw := 0x0484) (by decide +kernel) win_N0708)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2540) (tw := 0x00A4) (by decide +kernel) win_N0694)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2700) (tw := 0x00A4) (by decide +kernel) win_N0699)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2502) (tw := 0x00A4) (by decide +kernel) win_N0691)
      (edge_of_node (tb := 0x3500) (tw := 0x00A4) (by decide +kernel) win_N0790)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2510) (tw := 0x00A4) (by decide +kernel) win_N0692)
      (edge_of_node (tb := 0x2501) (tw := 0x00A4) (by decide +kernel) win_N0690))

theorem win_N0197 : WhiteWins 0x2140 0x0084 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2141) (tw := 0x0284) (by decide +kernel) win_N0682)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2150) (tw := 0x0284) (by decide +kernel) win_N0684)
      (edge_of_node (tb := 0x2160) (tw := 0x0284) (by decide +kernel) win_N0685)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2160) (tw := 0x0284) (by decide +kernel) win_N0685)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x3140) (tw := 0x0284) (by decide +kernel) win_N0789)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2150) (tw := 0x0284) (by decide +kernel) win_N0684)
      (edge_of_node (tb := 0x2141) (tw := 0x0284) (by decide +kernel) win_N0682))

theorem win_N0200 : WhiteWins 0x2088 0x0104 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3081) (tw := 0x010C) (by decide +kernel) win_N0781)
      (edge_of_node (tb := 0x3090) (tw := 0x010C) (by decide +kernel) win_N0783)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3082) (tw := 0x010C) (by decide +kernel) win_N0782)
      (edge_of_node (tb := 0x30A0) (tw := 0x010C) (by decide +kernel) win_N0784)
      (edge_of_node (tb := 0x3280) (tw := 0x010C) (by decide +kernel) win_N0788)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x30C0) (tw := 0x010C) (by decide +kernel) win_N0785)
      (edge_of_node (tb := 0x3480) (tw := 0x010C) (by decide +kernel) win_N0791)
      (edge_of_node (tb := 0x2888) (tw := 0x1104) (by decide +kernel) win_N0829)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3880) (tw := 0x010C) (by decide +kernel) win_N0798)
      (edge_of_node (tb := 0x1105) (tw := 0x2088) (by decide +kernel) win_N0859))

theorem win_N0201 : WhiteWins 0x20A0 0x0104 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x20A1) (tw := 0x0504) (by decide +kernel) win_N0710)
      (edge_of_node (tb := 0x20A2) (tw := 0x0504) (by decide +kernel) win_N0711)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20A8) (tw := 0x0504) (by decide +kernel) win_N0712)
      (edge_of_node (tb := 0x20A2) (tw := 0x0504) (by decide +kernel) win_N0711)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20E0) (tw := 0x0504) (by decide +kernel) win_N0714)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20E0) (tw := 0x0504) (by decide +kernel) win_N0714)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x28A0) (tw := 0x0504) (by decide +kernel) win_N0760)
      (edge_of_node (tb := 0x20A8) (tw := 0x0504) (by decide +kernel) win_N0712)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x28A0) (tw := 0x0504) (by decide +kernel) win_N0760)
      (edge_of_node (tb := 0x0505) (tw := 0x20A0) (by decide +kernel) win_N0839))

theorem win_N0202 : WhiteWins 0x20C0 0x0104 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2281) (tw := 0x0144) (by decide +kernel) win_N0678)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20C8) (tw := 0x0304) (by decide +kernel) win_N0686)
      (edge_of_node (tb := 0x2282) (tw := 0x0144) (by decide +kernel) win_N0679)
      (edge_of_node (tb := 0x22A0) (tw := 0x0144) (by decide +kernel) win_N0681)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2680) (tw := 0x0144) (by decide +kernel) win_N0700)
      (edge_of_node (tb := 0x28C0) (tw := 0x0304) (by decide +kernel) win_N0745)
      (edge_of_node (tb := 0x2288) (tw := 0x0144) (by decide +kernel) win_N0680)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A80) (tw := 0x0144) (by decide +kernel) win_N0738)
      (edge_of_node (tb := 0x0305) (tw := 0x20C0) (by decide +kernel) win_N0838))

theorem win_N0203 : WhiteWins 0x2300 0x0084 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2301) (tw := 0x00C4) (by decide +kernel) win_N0673)
      (edge_of_node (tb := 0x2302) (tw := 0x00C4) (by decide +kernel) win_N0674)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2310) (tw := 0x00C4) (by decide +kernel) win_N0675)
      (edge_of_node (tb := 0x2320) (tw := 0x00C4) (by decide +kernel) win_N0676)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2320) (tw := 0x00C4) (by decide +kernel) win_N0676)
      (edge_of_node (tb := 0x2302) (tw := 0x00C4) (by decide +kernel) win_N0674)
      (edge_of_node (tb := 0x3300) (tw := 0x00C4) (by decide +kernel) win_N0787)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2310) (tw := 0x00C4) (by decide +kernel) win_N0675)
      (edge_of_node (tb := 0x2301) (tw := 0x00C4) (by decide +kernel) win_N0673))

theorem win_N0204 : WhiteWins 0x2480 0x0104 :=
  node_of_edges' (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2481) (tw := 0x0124) (by decide +kernel) win_N0695)
      (edge_of_node (tb := 0x2482) (tw := 0x0124) (by decide +kernel) win_N0696)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2488) (tw := 0x0124) (by decide +kernel) win_N0697)
      (edge_of_node (tb := 0x2482) (tw := 0x0124) (by decide +kernel) win_N0696)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x24C0) (tw := 0x0124) (by decide +kernel) win_N0698)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x24C0) (tw := 0x0124) (by decide +kernel) win_N0698)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C80) (tw := 0x0124) (by decide +kernel) win_N0752)
      (edge_of_node (tb := 0x2488) (tw := 0x0124) (by decide +kernel) win_N0697)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2C80) (tw := 0x0124) (by decide +kernel) win_N0752)
      (edge_of_node (tb := 0x0125) (tw := 0x2480) (by decide +kernel) win_N0840))

theorem win_N0205 : WhiteWins 0x2810 0x0005 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2805) (tw := 0x1018) (by decide +kernel) win_N0817)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A04) (tw := 0x1018) (by decide +kernel) win_N0831)
      (edge_of_node (tb := 0x2824) (tw := 0x1018) (by decide +kernel) win_N0820)
      (edge_of_node (tb := 0x2806) (tw := 0x1018) (by decide +kernel) win_N0818)
      (edge_of_node (tb := 0x2016) (tw := 0x1808) (by decide +kernel) win_N0837)
      (edge_of_node (tb := 0x2C04) (tw := 0x1018) (by decide +kernel) win_N0834)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2015) (tw := 0x1808) (by decide +kernel) win_N0836)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel)))

theorem win_N0206 : WhiteWins 0x2804 0x0012 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0815) (tw := 0x2180) (by decide +kernel) win_N0849)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2850) (tw := 0x0184) (by decide +kernel) win_N0727)
      (edge_of_node (tb := 0x2C10) (tw := 0x0184) (by decide +kernel) win_N0753)
      (edge_of_node (tb := 0x0816) (tw := 0x2180) (by decide +kernel) win_N0850)
      (edge_of_node (tb := 0x2812) (tw := 0x0184) (by decide +kernel) win_N0725)
      (edge_of_node (tb := 0x2830) (tw := 0x0184) (by decide +kernel) win_N0726)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2811) (tw := 0x0184) (by decide +kernel) win_N0724)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3810) (tw := 0x0184) (by decide +kernel) win_N0800))

theorem win_N0207 : WhiteWins 0x2880 0x0104 :=
  node_of_edges' (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2881) (tw := 0x0114) (by decide +kernel) win_N0719)
      (edge_of_node (tb := 0x2882) (tw := 0x0114) (by decide +kernel) win_N0720)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2888) (tw := 0x0114) (by decide +kernel) win_N0721)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x28A0) (tw := 0x0114) (by decide +kernel) win_N0722)
      (edge_of_node (tb := 0x28C0) (tw := 0x0114) (by decide +kernel) win_N0723)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2A80) (tw := 0x0114) (by decide +kernel) win_N0737)
      (edge_of_node (tb := 0x2C80) (tw := 0x0114) (by decide +kernel) win_N0751)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3880) (tw := 0x0114) (by decide +kernel) win_N0799)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0116) (tw := 0x2880) (by decide +kernel) win_N0858)
      (edge_of_node (tb := 0x0115) (tw := 0x2880) (by decide +kernel) win_N0857))

theorem win_N0208 : WhiteWins 0x3100 0x0084 :=
  node_of_edges' (v := 3) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x3101) (tw := 0x008C) (by decide +kernel) win_N0774)
      (edge_of_node (tb := 0x3102) (tw := 0x008C) (by decide +kernel) win_N0775)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3110) (tw := 0x008C) (by decide +kernel) win_N0777)
      (edge_of_node (tb := 0x3120) (tw := 0x008C) (by decide +kernel) win_N0779)
      (edge_of_node (tb := 0x3140) (tw := 0x008C) (by decide +kernel) win_N0780)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3300) (tw := 0x008C) (by decide +kernel) win_N0786)
      (edge_of_node (tb := 0x3120) (tw := 0x008C) (by decide +kernel) win_N0779)
      (edge_of_node (tb := 0x3102) (tw := 0x008C) (by decide +kernel) win_N0775)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3110) (tw := 0x008C) (by decide +kernel) win_N0777)
      (edge_of_node (tb := 0x3101) (tw := 0x008C) (by decide +kernel) win_N0774))

theorem win_N0209 : WhiteWins 0x0105 0x2080 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5110) (tw := 0x080A) (by decide +kernel) win_N0878)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5011) (tw := 0x080A) (by decide +kernel) win_N0873)
      (edge_of_node (tb := 0x5110) (tw := 0x080A) (by decide +kernel) win_N0878)
      (edge_of_node (tb := 0x5210) (tw := 0x080A) (by decide +kernel) win_N0879)
      (edge_of_node (tb := 0x5030) (tw := 0x080A) (by decide +kernel) win_N0875)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5030) (tw := 0x080A) (by decide +kernel) win_N0875)
      (edge_of_node (tb := 0x5050) (tw := 0x080A) (by decide +kernel) win_N0876)
      (edge_of_node (tb := 0x5014) (tw := 0x080A) (by decide +kernel) win_N0874)
      (edge_of_node (tb := 0x5011) (tw := 0x080A) (by decide +kernel) win_N0873)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x5014) (tw := 0x080A) (by decide +kernel) win_N0874)
      (edge_illegal (by decide +kernel)))

theorem win_N0211 : WhiteWins 0x9010 0x0009 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9082) (tw := 0x0109) (by decide +kernel) win_N0891)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x90C0) (tw := 0x0109) (by decide +kernel) win_N0894)
      (edge_of_node (tb := 0x90A0) (tw := 0x0109) (by decide +kernel) win_N0893)
      (edge_of_node (tb := 0x9090) (tw := 0x0109) (by decide +kernel) win_N0892)
      (edge_of_node (tb := 0x9880) (tw := 0x0109) (by decide +kernel) win_N0916)
      (edge_of_node (tb := 0x9480) (tw := 0x0109) (by decide +kernel) win_N0911)
      (edge_of_node (tb := 0x9280) (tw := 0x0109) (by decide +kernel) win_N0902)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB010) (tw := 0x0809) (by decide +kernel) win_N0935)
      (edge_of_node (tb := 0xB080) (tw := 0x0109) (by decide +kernel) win_N0933)
      (edge_illegal (by decide +kernel)))

theorem win_N0212 : WhiteWins 0x9020 0x0009 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9044) (tw := 0x0209) (by decide +kernel) win_N0904)
      (edge_of_node (tb := 0x9042) (tw := 0x0209) (by decide +kernel) win_N0903)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x90C0) (tw := 0x0209) (by decide +kernel) win_N0907)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9060) (tw := 0x0209) (by decide +kernel) win_N0906)
      (edge_of_node (tb := 0x9050) (tw := 0x0209) (by decide +kernel) win_N0905)
      (edge_of_node (tb := 0x9120) (tw := 0x0409) (by decide +kernel) win_N0914)
      (edge_of_node (tb := 0x9440) (tw := 0x0209) (by decide +kernel) win_N0913)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9140) (tw := 0x0209) (by decide +kernel) win_N0908)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80A8) (tw := 0x1401) (by decide +kernel) win_N0928)
      (edge_of_node (tb := 0x8288) (tw := 0x1041) (by decide +kernel) win_N0923)
      (edge_illegal (by decide +kernel)))

theorem win_N0213 : WhiteWins 0x9100 0x0009 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9102) (tw := 0x0089) (by decide +kernel) win_N0886)
      (edge_of_node (tb := 0x9104) (tw := 0x0089) (by decide +kernel) win_N0887)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9110) (tw := 0x0089) (by decide +kernel) win_N0888)
      (edge_of_node (tb := 0x9120) (tw := 0x0089) (by decide +kernel) win_N0889)
      (edge_of_node (tb := 0x9140) (tw := 0x0089) (by decide +kernel) win_N0890)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9300) (tw := 0x0089) (by decide +kernel) win_N0901)
      (edge_of_node (tb := 0x9500) (tw := 0x0089) (by decide +kernel) win_N0910)
      (edge_of_node (tb := 0x9900) (tw := 0x0019) (by decide +kernel) win_N0915)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0xB100) (tw := 0x0089) (by decide +kernel) win_N0932)
      (edge_of_node (tb := 0xB800) (tw := 0x0019) (by decide +kernel) win_N0934)
      (edge_illegal (by decide +kernel)))

theorem win_N0214 : WhiteWins 0x9200 0x0009 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9202) (tw := 0x0049) (by decide +kernel) win_N0895)
      (edge_of_node (tb := 0x9204) (tw := 0x0049) (by decide +kernel) win_N0896)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9210) (tw := 0x0049) (by decide +kernel) win_N0897)
      (edge_of_node (tb := 0x9220) (tw := 0x0049) (by decide +kernel) win_N0898)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9280) (tw := 0x0049) (by decide +kernel) win_N0899)
      (edge_of_node (tb := 0x9300) (tw := 0x0049) (by decide +kernel) win_N0900)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9600) (tw := 0x0029) (by decide +kernel) win_N0912)
      (edge_of_node (tb := 0x9500) (tw := 0x0029) (by decide +kernel) win_N0909)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x80C8) (tw := 0x1201) (by decide +kernel) win_N0925)
      (edge_of_node (tb := 0x8488) (tw := 0x1021) (by decide +kernel) win_N0926)
      (edge_illegal (by decide +kernel)))

theorem win_N0215 : WhiteWins 0x8088 0x1001 :=
  node_of_edges' (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x808A) (tw := 0x1101) (by decide +kernel) win_N0918)
      (edge_of_node (tb := 0x808C) (tw := 0x1101) (by decide +kernel) win_N0919)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8098) (tw := 0x1101) (by decide +kernel) win_N0920)
      (edge_of_node (tb := 0x80A8) (tw := 0x1101) (by decide +kernel) win_N0921)
      (edge_of_node (tb := 0x80C8) (tw := 0x1101) (by decide +kernel) win_N0922)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8288) (tw := 0x1101) (by decide +kernel) win_N0924)
      (edge_of_node (tb := 0x8488) (tw := 0x1101) (by decide +kernel) win_N0927)
      (edge_of_node (tb := 0x8888) (tw := 0x1011) (by decide +kernel) win_N0931)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x880A) (tw := 0x1011) (by decide +kernel) win_N0929)
      (edge_of_node (tb := 0x880C) (tw := 0x1011) (by decide +kernel) win_N0930)
      (edge_illegal (by decide +kernel)))

end Weak4
