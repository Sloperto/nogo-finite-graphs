/-
Weak4.Audit -- Stage 1b 최종 감사.  gen_weak4.py 가 만든 파일.
-/
import Weak4.Main

#check @nogo4x4_weak_solution
#print axioms nogo4x4_weak_solution

/-- 타입이 정확히 NoGo4.WeakSolution4x4 임을 다시 확인한다 (다르면 여기서 빌드가 실패한다). -/
example : NoGo4.WeakSolution4x4 := nogo4x4_weak_solution

#print NoGo4.WeakSolution4x4
#print NoGo4.BlackLoses
