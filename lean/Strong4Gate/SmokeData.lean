/-
Strong4Gate.SmokeData -- 스모크 테스트의 자료 (축소 증명서).  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import NoGo4.StrongCert
namespace Strong4Gate
open NoGo4

/-- rank 6 엔트리 하나: 흑 0x0054, 백 0x000B, 흑 차례, 값 0 (흑 패). -/
def sE6 : Tr := (.node .leaf 4295688276 0 .leaf)
/-- 그 자식인 rank 7 엔트리 6개. -/
def sE7 : Tr :=
  (.node (.node (.node .leaf 721236 6 .leaf) 722004 6 (.node .leaf 725076 6 .leaf)) 729172 9 (.node (.node .leaf 737364 13 .leaf) 753748 6 .leaf))
/-- 그 자식인 rank 7 T6 단말 2개. -/
def sL7 : Tr :=
  (.node (.node .leaf 721492 1 .leaf) 723028 1 .leaf)
/-- rank 7 엔트리들의 자식인 rank 8 T6 단말 6개. -/
def sL8 : Tr :=
  (.node (.node (.node .leaf 4297785684 0 .leaf) 4297786452 0 (.node .leaf 4297789524 0 .leaf)) 4297818196 0 (.node (.node .leaf 4312473684 0 .leaf) 4564140116 0 .leaf))

def sE : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, .shard sE6, .shard sE7]
def sL : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, .shard sL7, .shard sL8]

end Strong4Gate
