/-
Strong4Gate.E6Proof -- 보조: rank 6 엔트리 250개의 값 인증과 도달 닫힘.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.E6Table
namespace Strong4Gate
open NoGo4

theorem gE6_ok : gE6.all (entryCheck 6 (lookupL gE6E 7) (lookupL gE6L 7)) = true := by decide +kernel

end Strong4Gate
