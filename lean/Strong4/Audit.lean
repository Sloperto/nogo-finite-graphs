/-
Strong4.Audit -- Stage 2b 최종 감사.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Main

#check @nogo4x4_strong_solution
#check @nogo4x4_strong_move_label
#check @nogo4x4_empty_eval
#check @Strong4.entOK
#check @Strong4.leafOK
#check @Strong4.root
#print axioms nogo4x4_strong_solution
#print axioms nogo4x4_strong_move_label
#print axioms nogo4x4_empty_eval
#print axioms Strong4.entOK
#print axioms Strong4.leafOK
#print axioms Strong4.root
#print axioms Strong4.evalBoard

#print Strong4.evalBoard
#print NoGo4.StrongValueCorrect
#print NoGo4.Reachable

/-- 타입이 정확히 지시된 꼴임을 다시 확인한다 (다르면 여기서 빌드가 실패한다). -/
example : NoGo4.StrongValueCorrect Strong4.evalBoard := nogo4x4_strong_solution
example : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false := nogo4x4_empty_eval

/-- 덤: 강해결에서 약해결이 다시 나온다 (빈 판은 도달 가능하고 값이 false). -/
theorem nogo4x4_weak_solution_from_strong' : NoGo4.WeakSolution4x4 :=
  (nogo4x4_strong_solution _ _ NoGo4.Reachable.init).2 nogo4x4_empty_eval
#print axioms nogo4x4_weak_solution_from_strong'
