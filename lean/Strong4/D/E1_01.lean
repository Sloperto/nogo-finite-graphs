/-
Strong4.D.E1_01 -- 자료 묶음: 샤드 1개 (E1_001 .. E1_001).
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import NoGo4.StrongCert
namespace Strong4
open NoGo4

/-- 샤드 E1_001: 3개, 열쇠 1 .. 32. -/
def E1_001 : Tr :=
  (.node (.node .leaf 1 16 .leaf) 2 15 (.node .leaf 32 11 .leaf))

end Strong4
