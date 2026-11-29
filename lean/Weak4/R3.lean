/-
Weak4.R3 -- rank 3 전개 노드 30개 (N0004 .. N0033).  gen_weak4.py 가 만든 파일. 손으로 고치지 않는다.
출처: certificates/weak4_white_win/certificate.txt.  노드마다 정리 win_Nxxxx : WhiteWins 흑마스크 백마스크.
-/
import NoGo4.Cert
import Weak4.R5T
import Weak4.R5_01
import Weak4.R5_02
import Weak4.R5_03
import Weak4.R5_04
namespace Weak4
open NoGo4

theorem win_N0004 : WhiteWins 0x0101 0x0080 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x080C) (tw := 0x1010) (by decide +kernel) win_N0188)
      (edge_of_node (tb := 0x080A) (tw := 0x1010) (by decide +kernel) win_N0187)
      (edge_of_node (tb := 0x0809) (tw := 0x1010) (by decide +kernel) win_N0186)
      (edge_of_node (tb := 0x1110) (tw := 0x0808) (by decide +kernel) win_N0175)
      (edge_of_node (tb := 0x1210) (tw := 0x0808) (by decide +kernel) win_N0176)
      (edge_of_node (tb := 0x1410) (tw := 0x0808) (by decide +kernel) win_N0177)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1030) (tw := 0x0808) (by decide +kernel) win_N0171)
      (edge_of_node (tb := 0x1050) (tw := 0x0808) (by decide +kernel) win_N0172)
      (edge_of_node (tb := 0x1090) (tw := 0x0808) (by decide +kernel) win_N0173)
      (edge_of_node (tb := 0x1011) (tw := 0x0808) (by decide +kernel) win_N0168)
      (edge_of_node (tb := 0x1012) (tw := 0x0808) (by decide +kernel) win_N0169)
      (edge_of_node (tb := 0x1014) (tw := 0x0808) (by decide +kernel) win_N0170)
      (edge_illegal (by decide +kernel)))

theorem win_N0005 : WhiteWins 0x0102 0x0080 :=
  node_of_edges' (v := 2) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0103) (tw := 0x0084) (by decide +kernel) win_N0034)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0112) (tw := 0x0084) (by decide +kernel) win_N0035)
      (edge_of_node (tb := 0x0122) (tw := 0x0084) (by decide +kernel) win_N0036)
      (edge_of_node (tb := 0x0142) (tw := 0x0084) (by decide +kernel) win_N0037)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0302) (tw := 0x0084) (by decide +kernel) win_N0042)
      (edge_of_node (tb := 0x0502) (tw := 0x0084) (by decide +kernel) win_N0068)
      (edge_of_node (tb := 0x0904) (tw := 0x0012) (by decide +kernel) win_N0100)
      (edge_of_node (tb := 0x1102) (tw := 0x0084) (by decide +kernel) win_N0115)
      (edge_of_node (tb := 0x2102) (tw := 0x0084) (by decide +kernel) win_N0194)
      (edge_of_node (tb := 0x2804) (tw := 0x0012) (by decide +kernel) win_N0206)
      (edge_of_node (tb := 0x1804) (tw := 0x0012) (by decide +kernel) win_N0156))

theorem win_N0006 : WhiteWins 0x0104 0x0080 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0105) (tw := 0x2080) (by decide +kernel) win_N0209)
      (edge_of_node (tb := 0x2880) (tw := 0x0104) (by decide +kernel) win_N0207)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2088) (tw := 0x0104) (by decide +kernel) win_N0200)
      (edge_of_node (tb := 0x2880) (tw := 0x0104) (by decide +kernel) win_N0207)
      (edge_of_node (tb := 0x2480) (tw := 0x0104) (by decide +kernel) win_N0204)
      (edge_of_node (tb := 0x20C0) (tw := 0x0104) (by decide +kernel) win_N0202)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x20C0) (tw := 0x0104) (by decide +kernel) win_N0202)
      (edge_of_node (tb := 0x20A0) (tw := 0x0104) (by decide +kernel) win_N0201)
      (edge_of_node (tb := 0x2082) (tw := 0x0104) (by decide +kernel) win_N0199)
      (edge_of_node (tb := 0x2088) (tw := 0x0104) (by decide +kernel) win_N0200)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2082) (tw := 0x0104) (by decide +kernel) win_N0199)
      (edge_of_node (tb := 0x2081) (tw := 0x0104) (by decide +kernel) win_N0198))

theorem win_N0007 : WhiteWins 0x0108 0x0080 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0109) (tw := 0x1080) (by decide +kernel) win_N0178)
      (edge_of_node (tb := 0x010A) (tw := 0x1080) (by decide +kernel) win_N0179)
      (edge_of_node (tb := 0x010C) (tw := 0x1080) (by decide +kernel) win_N0180)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1880) (tw := 0x0108) (by decide +kernel) win_N0165)
      (edge_of_node (tb := 0x1480) (tw := 0x0108) (by decide +kernel) win_N0150)
      (edge_of_node (tb := 0x1280) (tw := 0x0108) (by decide +kernel) win_N0135)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x10C0) (tw := 0x0108) (by decide +kernel) win_N0127)
      (edge_of_node (tb := 0x10A0) (tw := 0x0108) (by decide +kernel) win_N0126)
      (edge_of_node (tb := 0x1090) (tw := 0x0108) (by decide +kernel) win_N0125)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1082) (tw := 0x0108) (by decide +kernel) win_N0124)
      (edge_of_node (tb := 0x1081) (tw := 0x0108) (by decide +kernel) win_N0123))

theorem win_N0008 : WhiteWins 0x0110 0x0080 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1110) (tw := 0x0801) (by decide +kernel) win_N0174)
      (edge_of_node (tb := 0x0112) (tw := 0x1080) (by decide +kernel) win_N0181)
      (edge_of_node (tb := 0x0114) (tw := 0x1080) (by decide +kernel) win_N0182)
      (edge_of_node (tb := 0x1880) (tw := 0x0108) (by decide +kernel) win_N0165)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0C80) (tw := 0x0108) (by decide +kernel) win_N0112)
      (edge_of_node (tb := 0x0A80) (tw := 0x0108) (by decide +kernel) win_N0111)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x08C0) (tw := 0x0108) (by decide +kernel) win_N0109)
      (edge_of_node (tb := 0x08A0) (tw := 0x0108) (by decide +kernel) win_N0108)
      (edge_of_node (tb := 0x0890) (tw := 0x0108) (by decide +kernel) win_N0107)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0882) (tw := 0x0108) (by decide +kernel) win_N0106)
      (edge_of_node (tb := 0x0881) (tw := 0x0108) (by decide +kernel) win_N0105))

theorem win_N0009 : WhiteWins 0x0120 0x0080 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0121) (tw := 0x0480) (by decide +kernel) win_N0090)
      (edge_of_node (tb := 0x0122) (tw := 0x0480) (by decide +kernel) win_N0091)
      (edge_of_node (tb := 0x0124) (tw := 0x0480) (by decide +kernel) win_N0092)
      (edge_of_node (tb := 0x0128) (tw := 0x0480) (by decide +kernel) win_N0093)
      (edge_of_node (tb := 0x0130) (tw := 0x0480) (by decide +kernel) win_N0094)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0680) (tw := 0x0120) (by decide +kernel) win_N0087)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x04C0) (tw := 0x0120) (by decide +kernel) win_N0081)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0490) (tw := 0x0120) (by decide +kernel) win_N0080)
      (edge_of_node (tb := 0x0488) (tw := 0x0120) (by decide +kernel) win_N0079)
      (edge_of_node (tb := 0x0484) (tw := 0x0120) (by decide +kernel) win_N0078)
      (edge_of_node (tb := 0x0482) (tw := 0x0120) (by decide +kernel) win_N0077)
      (edge_of_node (tb := 0x0481) (tw := 0x0120) (by decide +kernel) win_N0076))

theorem win_N0010 : WhiteWins 0x0140 0x0080 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0141) (tw := 0x0280) (by decide +kernel) win_N0056)
      (edge_of_node (tb := 0x0142) (tw := 0x0280) (by decide +kernel) win_N0057)
      (edge_of_node (tb := 0x0144) (tw := 0x0280) (by decide +kernel) win_N0058)
      (edge_of_node (tb := 0x0148) (tw := 0x0280) (by decide +kernel) win_N0059)
      (edge_of_node (tb := 0x0150) (tw := 0x0280) (by decide +kernel) win_N0060)
      (edge_of_node (tb := 0x0160) (tw := 0x0280) (by decide +kernel) win_N0061)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02A0) (tw := 0x0140) (by decide +kernel) win_N0055)
      (edge_of_node (tb := 0x0290) (tw := 0x0140) (by decide +kernel) win_N0054)
      (edge_of_node (tb := 0x0288) (tw := 0x0140) (by decide +kernel) win_N0053)
      (edge_of_node (tb := 0x0284) (tw := 0x0140) (by decide +kernel) win_N0052)
      (edge_of_node (tb := 0x0282) (tw := 0x0140) (by decide +kernel) win_N0051)
      (edge_of_node (tb := 0x0281) (tw := 0x0140) (by decide +kernel) win_N0050))

theorem win_N0011 : WhiteWins 0x0081 0x0100 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x001C) (tw := 0x1800) (by decide +kernel) win_N0191)
      (edge_of_node (tb := 0x001A) (tw := 0x1800) (by decide +kernel) win_N0190)
      (edge_of_node (tb := 0x0019) (tw := 0x1800) (by decide +kernel) win_N0189)
      (edge_of_node (tb := 0x1900) (tw := 0x0018) (by decide +kernel) win_N0163)
      (edge_of_node (tb := 0x1A00) (tw := 0x0018) (by decide +kernel) win_N0166)
      (edge_of_node (tb := 0x1C00) (tw := 0x0018) (by decide +kernel) win_N0167)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1820) (tw := 0x0018) (by decide +kernel) win_N0160)
      (edge_of_node (tb := 0x1840) (tw := 0x0018) (by decide +kernel) win_N0161)
      (edge_of_node (tb := 0x1880) (tw := 0x0018) (by decide +kernel) win_N0162)
      (edge_of_node (tb := 0x1801) (tw := 0x0018) (by decide +kernel) win_N0157)
      (edge_of_node (tb := 0x1802) (tw := 0x0018) (by decide +kernel) win_N0158)
      (edge_of_node (tb := 0x1804) (tw := 0x0018) (by decide +kernel) win_N0159)
      (edge_illegal (by decide +kernel)))

theorem win_N0012 : WhiteWins 0x0082 0x0100 :=
  node_of_edges' (v := 0) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0086) (tw := 0x0101) (by decide +kernel) win_N0038)
      (edge_of_node (tb := 0x008A) (tw := 0x0101) (by decide +kernel) win_N0039)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00A2) (tw := 0x0101) (by decide +kernel) win_N0040)
      (edge_of_node (tb := 0x00C2) (tw := 0x0101) (by decide +kernel) win_N0041)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0282) (tw := 0x0101) (by decide +kernel) win_N0049)
      (edge_of_node (tb := 0x0482) (tw := 0x0101) (by decide +kernel) win_N0075)
      (edge_of_node (tb := 0x0882) (tw := 0x0101) (by decide +kernel) win_N0104)
      (edge_of_node (tb := 0x1082) (tw := 0x0101) (by decide +kernel) win_N0122)
      (edge_of_node (tb := 0x2090) (tw := 0x0005) (by decide +kernel) win_N0192)
      (edge_of_node (tb := 0x2810) (tw := 0x0005) (by decide +kernel) win_N0205)
      (edge_of_node (tb := 0x1014) (tw := 0x0808) (by decide +kernel) win_N0170))

theorem win_N0013 : WhiteWins 0x0084 0x0100 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x2101) (tw := 0x0084) (by decide +kernel) win_N0193)
      (edge_of_node (tb := 0x2110) (tw := 0x0084) (by decide +kernel) win_N0195)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x3100) (tw := 0x0084) (by decide +kernel) win_N0208)
      (edge_of_node (tb := 0x2102) (tw := 0x0084) (by decide +kernel) win_N0194)
      (edge_of_node (tb := 0x2120) (tw := 0x0084) (by decide +kernel) win_N0196)
      (edge_of_node (tb := 0x2300) (tw := 0x0084) (by decide +kernel) win_N0203)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2140) (tw := 0x0084) (by decide +kernel) win_N0197)
      (edge_of_node (tb := 0x2120) (tw := 0x0084) (by decide +kernel) win_N0196)
      (edge_of_node (tb := 0x2110) (tw := 0x0084) (by decide +kernel) win_N0195)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x2102) (tw := 0x0084) (by decide +kernel) win_N0194)
      (edge_of_node (tb := 0x2101) (tw := 0x0084) (by decide +kernel) win_N0193))

theorem win_N0014 : WhiteWins 0x0088 0x0100 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0089) (tw := 0x1100) (by decide +kernel) win_N0183)
      (edge_of_node (tb := 0x008A) (tw := 0x1100) (by decide +kernel) win_N0184)
      (edge_of_node (tb := 0x008C) (tw := 0x1100) (by decide +kernel) win_N0185)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1900) (tw := 0x0088) (by decide +kernel) win_N0164)
      (edge_of_node (tb := 0x1500) (tw := 0x0088) (by decide +kernel) win_N0149)
      (edge_of_node (tb := 0x1300) (tw := 0x0088) (by decide +kernel) win_N0134)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1140) (tw := 0x0088) (by decide +kernel) win_N0121)
      (edge_of_node (tb := 0x1120) (tw := 0x0088) (by decide +kernel) win_N0120)
      (edge_of_node (tb := 0x1110) (tw := 0x0088) (by decide +kernel) win_N0119)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1104) (tw := 0x0088) (by decide +kernel) win_N0118)
      (edge_of_node (tb := 0x1102) (tw := 0x0088) (by decide +kernel) win_N0117)
      (edge_of_node (tb := 0x1101) (tw := 0x0088) (by decide +kernel) win_N0116))

theorem win_N0015 : WhiteWins 0x0090 0x0100 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0091) (tw := 0x0900) (by decide +kernel) win_N0113)
      (edge_of_node (tb := 0x0092) (tw := 0x0900) (by decide +kernel) win_N0114)
      (edge_of_node (tb := 0x0092) (tw := 0x0900) (by decide +kernel) win_N0114)
      (edge_of_node (tb := 0x0091) (tw := 0x0900) (by decide +kernel) win_N0113)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0B00) (tw := 0x0090) (by decide +kernel) win_N0110)
      (edge_of_node (tb := 0x0B00) (tw := 0x0090) (by decide +kernel) win_N0110)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0920) (tw := 0x0090) (by decide +kernel) win_N0103)
      (edge_of_node (tb := 0x0920) (tw := 0x0090) (by decide +kernel) win_N0103)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0901) (tw := 0x0090) (by decide +kernel) win_N0101)
      (edge_of_node (tb := 0x0902) (tw := 0x0090) (by decide +kernel) win_N0102)
      (edge_of_node (tb := 0x0902) (tw := 0x0090) (by decide +kernel) win_N0102)
      (edge_of_node (tb := 0x0901) (tw := 0x0090) (by decide +kernel) win_N0101))

theorem win_N0016 : WhiteWins 0x00A0 0x0100 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00A1) (tw := 0x0500) (by decide +kernel) win_N0095)
      (edge_of_node (tb := 0x00A2) (tw := 0x0500) (by decide +kernel) win_N0096)
      (edge_of_node (tb := 0x00A4) (tw := 0x0500) (by decide +kernel) win_N0097)
      (edge_of_node (tb := 0x00A8) (tw := 0x0500) (by decide +kernel) win_N0098)
      (edge_of_node (tb := 0x00B0) (tw := 0x0500) (by decide +kernel) win_N0099)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0700) (tw := 0x00A0) (by decide +kernel) win_N0086)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0540) (tw := 0x00A0) (by decide +kernel) win_N0074)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0510) (tw := 0x00A0) (by decide +kernel) win_N0073)
      (edge_of_node (tb := 0x0508) (tw := 0x00A0) (by decide +kernel) win_N0072)
      (edge_of_node (tb := 0x0504) (tw := 0x00A0) (by decide +kernel) win_N0071)
      (edge_of_node (tb := 0x0502) (tw := 0x00A0) (by decide +kernel) win_N0070)
      (edge_of_node (tb := 0x0501) (tw := 0x00A0) (by decide +kernel) win_N0069))

theorem win_N0017 : WhiteWins 0x00C0 0x0100 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00C1) (tw := 0x0300) (by decide +kernel) win_N0062)
      (edge_of_node (tb := 0x00C2) (tw := 0x0300) (by decide +kernel) win_N0063)
      (edge_of_node (tb := 0x00C4) (tw := 0x0300) (by decide +kernel) win_N0064)
      (edge_of_node (tb := 0x00C8) (tw := 0x0300) (by decide +kernel) win_N0065)
      (edge_of_node (tb := 0x00D0) (tw := 0x0300) (by decide +kernel) win_N0066)
      (edge_of_node (tb := 0x00E0) (tw := 0x0300) (by decide +kernel) win_N0067)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0320) (tw := 0x00C0) (by decide +kernel) win_N0048)
      (edge_of_node (tb := 0x0310) (tw := 0x00C0) (by decide +kernel) win_N0047)
      (edge_of_node (tb := 0x0308) (tw := 0x00C0) (by decide +kernel) win_N0046)
      (edge_of_node (tb := 0x0304) (tw := 0x00C0) (by decide +kernel) win_N0045)
      (edge_of_node (tb := 0x0302) (tw := 0x00C0) (by decide +kernel) win_N0044)
      (edge_of_node (tb := 0x0301) (tw := 0x00C0) (by decide +kernel) win_N0043))

theorem win_N0018 : WhiteWins 0x0201 0x0040 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1500) (tw := 0x0028) (by decide +kernel) win_N0148)
      (edge_of_node (tb := 0x1410) (tw := 0x0028) (by decide +kernel) win_N0145)
      (edge_of_node (tb := 0x1401) (tw := 0x0028) (by decide +kernel) win_N0142)
      (edge_of_node (tb := 0x1120) (tw := 0x0408) (by decide +kernel) win_N0155)
      (edge_of_node (tb := 0x1600) (tw := 0x0028) (by decide +kernel) win_N0151)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1402) (tw := 0x0028) (by decide +kernel) win_N0143)
      (edge_of_node (tb := 0x1030) (tw := 0x0408) (by decide +kernel) win_N0154)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1440) (tw := 0x0028) (by decide +kernel) win_N0146)
      (edge_of_node (tb := 0x1404) (tw := 0x0028) (by decide +kernel) win_N0144)
      (edge_of_node (tb := 0x1021) (tw := 0x0408) (by decide +kernel) win_N0152)
      (edge_of_node (tb := 0x1022) (tw := 0x0408) (by decide +kernel) win_N0153)
      (edge_of_node (tb := 0x1480) (tw := 0x0028) (by decide +kernel) win_N0147)
      (edge_illegal (by decide +kernel)))

theorem win_N0019 : WhiteWins 0x0202 0x0040 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x00A8) (tw := 0x0500) (by decide +kernel) win_N0098)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0510) (tw := 0x00A0) (by decide +kernel) win_N0073)
      (edge_of_node (tb := 0x0501) (tw := 0x00A0) (by decide +kernel) win_N0069)
      (edge_of_node (tb := 0x00A4) (tw := 0x0500) (by decide +kernel) win_N0097)
      (edge_of_node (tb := 0x0700) (tw := 0x00A0) (by decide +kernel) win_N0086)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0502) (tw := 0x00A0) (by decide +kernel) win_N0070)
      (edge_of_node (tb := 0x00A2) (tw := 0x0500) (by decide +kernel) win_N0096)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0540) (tw := 0x00A0) (by decide +kernel) win_N0074)
      (edge_of_node (tb := 0x0504) (tw := 0x00A0) (by decide +kernel) win_N0071)
      (edge_of_node (tb := 0x00A1) (tw := 0x0500) (by decide +kernel) win_N0095)
      (edge_of_node (tb := 0x00B0) (tw := 0x0500) (by decide +kernel) win_N0099)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0508) (tw := 0x00A0) (by decide +kernel) win_N0072))

theorem win_N0020 : WhiteWins 0x0204 0x0040 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0141) (tw := 0x0280) (by decide +kernel) win_N0056)
      (edge_of_node (tb := 0x0150) (tw := 0x0280) (by decide +kernel) win_N0060)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0288) (tw := 0x0140) (by decide +kernel) win_N0053)
      (edge_of_node (tb := 0x0142) (tw := 0x0280) (by decide +kernel) win_N0057)
      (edge_of_node (tb := 0x0160) (tw := 0x0280) (by decide +kernel) win_N0061)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0284) (tw := 0x0140) (by decide +kernel) win_N0052)
      (edge_of_node (tb := 0x0144) (tw := 0x0280) (by decide +kernel) win_N0058)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x02A0) (tw := 0x0140) (by decide +kernel) win_N0055)
      (edge_of_node (tb := 0x0282) (tw := 0x0140) (by decide +kernel) win_N0051)
      (edge_of_node (tb := 0x0148) (tw := 0x0280) (by decide +kernel) win_N0059)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0290) (tw := 0x0140) (by decide +kernel) win_N0054)
      (edge_of_node (tb := 0x0281) (tw := 0x0140) (by decide +kernel) win_N0050))

theorem win_N0021 : WhiteWins 0x0208 0x0040 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1041) (tw := 0x0208) (by decide +kernel) win_N0136)
      (edge_of_node (tb := 0x1050) (tw := 0x0208) (by decide +kernel) win_N0139)
      (edge_of_node (tb := 0x1140) (tw := 0x0208) (by decide +kernel) win_N0141)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1042) (tw := 0x0208) (by decide +kernel) win_N0137)
      (edge_of_node (tb := 0x1060) (tw := 0x0208) (by decide +kernel) win_N0140)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1140) (tw := 0x0208) (by decide +kernel) win_N0141)
      (edge_of_node (tb := 0x1044) (tw := 0x0208) (by decide +kernel) win_N0138)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1060) (tw := 0x0208) (by decide +kernel) win_N0140)
      (edge_of_node (tb := 0x1050) (tw := 0x0208) (by decide +kernel) win_N0139)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1044) (tw := 0x0208) (by decide +kernel) win_N0138)
      (edge_of_node (tb := 0x1042) (tw := 0x0208) (by decide +kernel) win_N0137)
      (edge_of_node (tb := 0x1041) (tw := 0x0208) (by decide +kernel) win_N0136))

theorem win_N0022 : WhiteWins 0x0210 0x0040 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0488) (tw := 0x0120) (by decide +kernel) win_N0079)
      (edge_of_node (tb := 0x0484) (tw := 0x0120) (by decide +kernel) win_N0078)
      (edge_of_node (tb := 0x0482) (tw := 0x0120) (by decide +kernel) win_N0077)
      (edge_of_node (tb := 0x0481) (tw := 0x0120) (by decide +kernel) win_N0076)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x04C0) (tw := 0x0120) (by decide +kernel) win_N0081)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0490) (tw := 0x0120) (by decide +kernel) win_N0080)
      (edge_of_node (tb := 0x0130) (tw := 0x0480) (by decide +kernel) win_N0094)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0680) (tw := 0x0120) (by decide +kernel) win_N0087)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0121) (tw := 0x0480) (by decide +kernel) win_N0090)
      (edge_of_node (tb := 0x0122) (tw := 0x0480) (by decide +kernel) win_N0091)
      (edge_of_node (tb := 0x0124) (tw := 0x0480) (by decide +kernel) win_N0092)
      (edge_of_node (tb := 0x0128) (tw := 0x0480) (by decide +kernel) win_N0093))

theorem win_N0023 : WhiteWins 0x0220 0x0040 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0448) (tw := 0x0220) (by decide +kernel) win_N0088)
      (edge_of_node (tb := 0x0700) (tw := 0x0060) (by decide +kernel) win_N0085)
      (edge_of_node (tb := 0x0610) (tw := 0x0060) (by decide +kernel) win_N0084)
      (edge_of_node (tb := 0x0601) (tw := 0x0060) (by decide +kernel) win_N0082)
      (edge_of_node (tb := 0x04C0) (tw := 0x0220) (by decide +kernel) win_N0089)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0602) (tw := 0x0060) (by decide +kernel) win_N0083)
      (edge_of_node (tb := 0x04C0) (tw := 0x0220) (by decide +kernel) win_N0089)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0602) (tw := 0x0060) (by decide +kernel) win_N0083)
      (edge_of_node (tb := 0x0448) (tw := 0x0220) (by decide +kernel) win_N0088)
      (edge_of_node (tb := 0x0700) (tw := 0x0060) (by decide +kernel) win_N0085)
      (edge_of_node (tb := 0x0610) (tw := 0x0060) (by decide +kernel) win_N0084)
      (edge_of_node (tb := 0x0601) (tw := 0x0060) (by decide +kernel) win_N0082))

theorem win_N0024 : WhiteWins 0x0300 0x0040 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0301) (tw := 0x00C0) (by decide +kernel) win_N0043)
      (edge_of_node (tb := 0x0302) (tw := 0x00C0) (by decide +kernel) win_N0044)
      (edge_of_node (tb := 0x0304) (tw := 0x00C0) (by decide +kernel) win_N0045)
      (edge_of_node (tb := 0x0308) (tw := 0x00C0) (by decide +kernel) win_N0046)
      (edge_of_node (tb := 0x0310) (tw := 0x00C0) (by decide +kernel) win_N0047)
      (edge_of_node (tb := 0x0320) (tw := 0x00C0) (by decide +kernel) win_N0048)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x00E0) (tw := 0x0300) (by decide +kernel) win_N0067)
      (edge_of_node (tb := 0x00D0) (tw := 0x0300) (by decide +kernel) win_N0066)
      (edge_of_node (tb := 0x00C8) (tw := 0x0300) (by decide +kernel) win_N0065)
      (edge_of_node (tb := 0x00C4) (tw := 0x0300) (by decide +kernel) win_N0064)
      (edge_of_node (tb := 0x00C2) (tw := 0x0300) (by decide +kernel) win_N0063)
      (edge_of_node (tb := 0x00C1) (tw := 0x0300) (by decide +kernel) win_N0062))

theorem win_N0025 : WhiteWins 0x0048 0x0200 :=
  node_of_edges' (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1201) (tw := 0x0048) (by decide +kernel) win_N0128)
      (edge_of_node (tb := 0x1210) (tw := 0x0048) (by decide +kernel) win_N0131)
      (edge_of_node (tb := 0x1300) (tw := 0x0048) (by decide +kernel) win_N0133)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1202) (tw := 0x0048) (by decide +kernel) win_N0129)
      (edge_of_node (tb := 0x1220) (tw := 0x0048) (by decide +kernel) win_N0132)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1300) (tw := 0x0048) (by decide +kernel) win_N0133)
      (edge_of_node (tb := 0x1204) (tw := 0x0048) (by decide +kernel) win_N0130)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1220) (tw := 0x0048) (by decide +kernel) win_N0132)
      (edge_of_node (tb := 0x1210) (tw := 0x0048) (by decide +kernel) win_N0131)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1204) (tw := 0x0048) (by decide +kernel) win_N0130)
      (edge_of_node (tb := 0x1202) (tw := 0x0048) (by decide +kernel) win_N0129)
      (edge_of_node (tb := 0x1201) (tw := 0x0048) (by decide +kernel) win_N0128))

theorem win_N0026 : WhiteWins 0x1001 0x0008 :=
  node_of_edges' (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9100) (tw := 0x0009) (by decide +kernel) win_N0213)
      (edge_of_node (tb := 0x9010) (tw := 0x0009) (by decide +kernel) win_N0211)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x8088) (tw := 0x1001) (by decide +kernel) win_N0215)
      (edge_of_node (tb := 0x9200) (tw := 0x0009) (by decide +kernel) win_N0214)
      (edge_of_node (tb := 0x9020) (tw := 0x0009) (by decide +kernel) win_N0212)
      (edge_of_node (tb := 0x9002) (tw := 0x0009) (by decide +kernel) win_N0210)
      (edge_of_node (tb := 0x8088) (tw := 0x1001) (by decide +kernel) win_N0215)
      (edge_of_node (tb := 0x9200) (tw := 0x0009) (by decide +kernel) win_N0214)
      (edge_of_node (tb := 0x9020) (tw := 0x0009) (by decide +kernel) win_N0212)
      (edge_of_node (tb := 0x9002) (tw := 0x0009) (by decide +kernel) win_N0210)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x9100) (tw := 0x0009) (by decide +kernel) win_N0213)
      (edge_of_node (tb := 0x9010) (tw := 0x0009) (by decide +kernel) win_N0211)
      (edge_illegal (by decide +kernel)))

theorem win_N0027 : WhiteWins 0x1002 0x0008 :=
  node_of_edges' (v := 14) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0019) (tw := 0x1800) (by decide +kernel) win_N0189)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1880) (tw := 0x0018) (by decide +kernel) win_N0162)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x001A) (tw := 0x1800) (by decide +kernel) win_N0190)
      (edge_of_node (tb := 0x1C00) (tw := 0x0018) (by decide +kernel) win_N0167)
      (edge_of_node (tb := 0x1840) (tw := 0x0018) (by decide +kernel) win_N0161)
      (edge_of_node (tb := 0x1804) (tw := 0x0018) (by decide +kernel) win_N0159)
      (edge_of_node (tb := 0x001C) (tw := 0x1800) (by decide +kernel) win_N0191)
      (edge_of_node (tb := 0x1A00) (tw := 0x0018) (by decide +kernel) win_N0166)
      (edge_of_node (tb := 0x1820) (tw := 0x0018) (by decide +kernel) win_N0160)
      (edge_of_node (tb := 0x1802) (tw := 0x0018) (by decide +kernel) win_N0158)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1900) (tw := 0x0018) (by decide +kernel) win_N0163)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1801) (tw := 0x0018) (by decide +kernel) win_N0157))

theorem win_N0028 : WhiteWins 0x1004 0x0008 :=
  node_of_edges' (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0109) (tw := 0x1080) (by decide +kernel) win_N0178)
      (edge_of_node (tb := 0x1880) (tw := 0x0108) (by decide +kernel) win_N0165)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x010A) (tw := 0x1080) (by decide +kernel) win_N0179)
      (edge_of_node (tb := 0x1480) (tw := 0x0108) (by decide +kernel) win_N0150)
      (edge_of_node (tb := 0x10C0) (tw := 0x0108) (by decide +kernel) win_N0127)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x010C) (tw := 0x1080) (by decide +kernel) win_N0180)
      (edge_of_node (tb := 0x1280) (tw := 0x0108) (by decide +kernel) win_N0135)
      (edge_of_node (tb := 0x10A0) (tw := 0x0108) (by decide +kernel) win_N0126)
      (edge_of_node (tb := 0x1082) (tw := 0x0108) (by decide +kernel) win_N0124)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1090) (tw := 0x0108) (by decide +kernel) win_N0125)
      (edge_of_node (tb := 0x1081) (tw := 0x0108) (by decide +kernel) win_N0123))

theorem win_N0029 : WhiteWins 0x1010 0x0008 :=
  node_of_edges' (v := 11) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1011) (tw := 0x0808) (by decide +kernel) win_N0168)
      (edge_of_node (tb := 0x1012) (tw := 0x0808) (by decide +kernel) win_N0169)
      (edge_of_node (tb := 0x1014) (tw := 0x0808) (by decide +kernel) win_N0170)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1030) (tw := 0x0808) (by decide +kernel) win_N0171)
      (edge_of_node (tb := 0x1050) (tw := 0x0808) (by decide +kernel) win_N0172)
      (edge_of_node (tb := 0x1090) (tw := 0x0808) (by decide +kernel) win_N0173)
      (edge_of_node (tb := 0x1110) (tw := 0x0808) (by decide +kernel) win_N0175)
      (edge_of_node (tb := 0x1210) (tw := 0x0808) (by decide +kernel) win_N0176)
      (edge_of_node (tb := 0x1410) (tw := 0x0808) (by decide +kernel) win_N0177)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x080C) (tw := 0x1010) (by decide +kernel) win_N0188)
      (edge_of_node (tb := 0x080A) (tw := 0x1010) (by decide +kernel) win_N0187)
      (edge_of_node (tb := 0x0809) (tw := 0x1010) (by decide +kernel) win_N0186))

theorem win_N0030 : WhiteWins 0x1020 0x0008 :=
  node_of_edges' (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1021) (tw := 0x0408) (by decide +kernel) win_N0152)
      (edge_of_node (tb := 0x1022) (tw := 0x0408) (by decide +kernel) win_N0153)
      (edge_of_node (tb := 0x1480) (tw := 0x0028) (by decide +kernel) win_N0147)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1030) (tw := 0x0408) (by decide +kernel) win_N0154)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1440) (tw := 0x0028) (by decide +kernel) win_N0146)
      (edge_of_node (tb := 0x1404) (tw := 0x0028) (by decide +kernel) win_N0144)
      (edge_of_node (tb := 0x1120) (tw := 0x0408) (by decide +kernel) win_N0155)
      (edge_of_node (tb := 0x1600) (tw := 0x0028) (by decide +kernel) win_N0151)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1402) (tw := 0x0028) (by decide +kernel) win_N0143)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1500) (tw := 0x0028) (by decide +kernel) win_N0148)
      (edge_of_node (tb := 0x1410) (tw := 0x0028) (by decide +kernel) win_N0145)
      (edge_of_node (tb := 0x1401) (tw := 0x0028) (by decide +kernel) win_N0142))

theorem win_N0031 : WhiteWins 0x1040 0x0008 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1041) (tw := 0x0208) (by decide +kernel) win_N0136)
      (edge_of_node (tb := 0x1042) (tw := 0x0208) (by decide +kernel) win_N0137)
      (edge_of_node (tb := 0x1044) (tw := 0x0208) (by decide +kernel) win_N0138)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1050) (tw := 0x0208) (by decide +kernel) win_N0139)
      (edge_of_node (tb := 0x1060) (tw := 0x0208) (by decide +kernel) win_N0140)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1044) (tw := 0x0208) (by decide +kernel) win_N0138)
      (edge_of_node (tb := 0x1140) (tw := 0x0208) (by decide +kernel) win_N0141)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1060) (tw := 0x0208) (by decide +kernel) win_N0140)
      (edge_of_node (tb := 0x1042) (tw := 0x0208) (by decide +kernel) win_N0137)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1140) (tw := 0x0208) (by decide +kernel) win_N0141)
      (edge_of_node (tb := 0x1050) (tw := 0x0208) (by decide +kernel) win_N0139)
      (edge_of_node (tb := 0x1041) (tw := 0x0208) (by decide +kernel) win_N0136))

theorem win_N0032 : WhiteWins 0x1100 0x0008 :=
  node_of_edges' (v := 7) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1101) (tw := 0x0088) (by decide +kernel) win_N0116)
      (edge_of_node (tb := 0x1102) (tw := 0x0088) (by decide +kernel) win_N0117)
      (edge_of_node (tb := 0x1104) (tw := 0x0088) (by decide +kernel) win_N0118)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1110) (tw := 0x0088) (by decide +kernel) win_N0119)
      (edge_of_node (tb := 0x1120) (tw := 0x0088) (by decide +kernel) win_N0120)
      (edge_of_node (tb := 0x1140) (tw := 0x0088) (by decide +kernel) win_N0121)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1300) (tw := 0x0088) (by decide +kernel) win_N0134)
      (edge_of_node (tb := 0x1500) (tw := 0x0088) (by decide +kernel) win_N0149)
      (edge_of_node (tb := 0x1900) (tw := 0x0088) (by decide +kernel) win_N0164)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x008C) (tw := 0x1100) (by decide +kernel) win_N0185)
      (edge_of_node (tb := 0x008A) (tw := 0x1100) (by decide +kernel) win_N0184)
      (edge_of_node (tb := 0x0089) (tw := 0x1100) (by decide +kernel) win_N0183))

theorem win_N0033 : WhiteWins 0x1200 0x0008 :=
  node_of_edges' (v := 6) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x1201) (tw := 0x0048) (by decide +kernel) win_N0128)
      (edge_of_node (tb := 0x1202) (tw := 0x0048) (by decide +kernel) win_N0129)
      (edge_of_node (tb := 0x1204) (tw := 0x0048) (by decide +kernel) win_N0130)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1210) (tw := 0x0048) (by decide +kernel) win_N0131)
      (edge_of_node (tb := 0x1220) (tw := 0x0048) (by decide +kernel) win_N0132)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1204) (tw := 0x0048) (by decide +kernel) win_N0130)
      (edge_of_node (tb := 0x1300) (tw := 0x0048) (by decide +kernel) win_N0133)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1220) (tw := 0x0048) (by decide +kernel) win_N0132)
      (edge_of_node (tb := 0x1202) (tw := 0x0048) (by decide +kernel) win_N0129)
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x1300) (tw := 0x0048) (by decide +kernel) win_N0133)
      (edge_of_node (tb := 0x1210) (tw := 0x0048) (by decide +kernel) win_N0131)
      (edge_of_node (tb := 0x1201) (tw := 0x0048) (by decide +kernel) win_N0128))

end Weak4
