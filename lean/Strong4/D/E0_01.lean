/-
Strong4.D.E0_01 -- 자료 묶음: 샤드 1개 (E0_001 .. E0_001).
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import NoGo4.StrongCert
namespace Strong4
open NoGo4

/-- 샤드 E0_001: 1개, 열쇠 4294967296 .. 4294967296. -/
def E0_001 : Tr :=
  (.node .leaf 4294967296 0 .leaf)

end Strong4
