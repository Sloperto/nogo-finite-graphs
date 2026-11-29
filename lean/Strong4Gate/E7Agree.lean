/-
Strong4Gate.E7Agree -- 게이트 2: 그 버킷에서 evalMask 가 표의 값과 일치.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.E7Table
namespace Strong4Gate
open NoGo4

theorem gE7_agree : gE7.all (agreeCheck (lookupL gE)) = true := by decide +kernel

end Strong4Gate
