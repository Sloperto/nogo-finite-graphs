/-
Strong4Gate.Audit -- Stage 2a 감사.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.SmokeProof
import Strong4Gate.LeafProof
import Strong4Gate.E7Proof
import Strong4Gate.E7Agree
import Strong4Gate.E6Proof

#print NoGo4.Reachable
#print NoGo4.StrongValueCorrect
#print NoGo4.Cert
#print NoGo4.ValCert
#check @NoGo4.canon_img
#check @NoGo4.small_img
#check @NoGo4.leaf_value
#check @NoGo4.table_value
#check @NoGo4.reach_covered
#check @NoGo4.strong_sound
#check @NoGo4.strong_of_lists
#check @NoGo4.value_iff
#check @NoGo4.move_label
#check @Strong4Gate.gLeaf_ok
#check @Strong4Gate.gE7_ok
#check @Strong4Gate.gE7_agree
#check @Strong4Gate.gE6_ok
#check @Strong4Gate.smokeCert
#check @Strong4Gate.smoke_value
#check @Strong4Gate.smoke_eval
#print axioms NoGo4.canon_img
#print axioms NoGo4.small_img
#print axioms NoGo4.leaf_value
#print axioms NoGo4.table_value
#print axioms NoGo4.reach_covered
#print axioms NoGo4.strong_sound
#print axioms NoGo4.strong_of_lists
#print axioms NoGo4.value_iff
#print axioms NoGo4.move_label
#print axioms Strong4Gate.gLeaf_ok
#print axioms Strong4Gate.gE7_ok
#print axioms Strong4Gate.gE7_agree
#print axioms Strong4Gate.gE6_ok
#print axioms Strong4Gate.smokeCert
#print axioms Strong4Gate.smoke_value
#print axioms Strong4Gate.smoke_eval
#print axioms NoGo4.evalBoardWith
#print axioms Strong4Gate.smokeEval

/-- 일반 정리의 결론이 사양의 명제 그대로임을 다시 확인한다. -/
example {E L : List NoGo4.Dir} (hE : NoGo4.EntOK E L 0 E) (hL : NoGo4.LeafOK L)
    (hroot : (NoGo4.lookupL E 0 (NoGo4.canonKey 0 0 true)).isSome = true) :
    NoGo4.StrongValueCorrect (NoGo4.evalBoardWith (NoGo4.lookupL E)) := NoGo4.strong_of_lists hE hL hroot
