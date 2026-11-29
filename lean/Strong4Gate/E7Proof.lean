/-
Strong4Gate.E7Proof -- 게이트 2: rank 7 엔트리 250개의 값 인증과 도달 닫힘.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.E7Table
namespace Strong4Gate
open NoGo4

theorem gE7_ok : gE7.all (entryCheck 7 (lookupL gE 8) (lookupL gL 8)) = true := by decide +kernel

end Strong4Gate
