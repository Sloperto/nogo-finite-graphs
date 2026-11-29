/-
Strong4Gate.SmokeProof -- 스모크 테스트: 축소 증명서에서 사양 수준의 정리까지.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.SmokeData
namespace Strong4Gate
open NoGo4

theorem s7_0000 : leafCheck 721492 1 = true := by decide +kernel
theorem s7_0001 : leafCheck 723028 1 = true := by decide +kernel

theorem sL7_ok : sL7.all leafCheck = true :=
  (Tr.all_node s7_0001 (Tr.all_node s7_0000 Tr.all_leaf Tr.all_leaf) Tr.all_leaf)

theorem s8_0000 : leafCheck 4297785684 0 = true := by decide +kernel
theorem s8_0001 : leafCheck 4297786452 0 = true := by decide +kernel
theorem s8_0002 : leafCheck 4297789524 0 = true := by decide +kernel
theorem s8_0003 : leafCheck 4297818196 0 = true := by decide +kernel
theorem s8_0004 : leafCheck 4312473684 0 = true := by decide +kernel
theorem s8_0005 : leafCheck 4564140116 0 = true := by decide +kernel

theorem sL8_ok : sL8.all leafCheck = true :=
  (Tr.all_node s8_0003 (Tr.all_node s8_0001 (Tr.all_node s8_0000 Tr.all_leaf Tr.all_leaf) (Tr.all_node s8_0002 Tr.all_leaf Tr.all_leaf)) (Tr.all_node s8_0005 (Tr.all_node s8_0004 Tr.all_leaf Tr.all_leaf) Tr.all_leaf))

theorem sE7_ok : sE7.all (entryCheck 7 (lookupL sE 8) (lookupL sL 8)) = true := by decide +kernel
theorem sE6_ok : sE6.all (entryCheck 6 (lookupL sE 7) (lookupL sL 7)) = true := by decide +kernel

theorem sEntOK : EntOK sE sL 0 sE :=
  (EntOK.cons (Dir.empty_allP _) (EntOK.cons (Dir.empty_allP _) (EntOK.cons (Dir.empty_allP _) (EntOK.cons (Dir.empty_allP _) (EntOK.cons (Dir.empty_allP _) (EntOK.cons (Dir.empty_allP _) (EntOK.cons sE6_ok (EntOK.cons sE7_ok EntOK.nil))))))))

theorem sLeafOK : LeafOK sL :=
  (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons sL7_ok (LeafOK.cons sL8_ok LeafOK.nil)))))))))

/-- 축소 증명서의 값 인증 조건. -/
theorem smokeCert : ValCert 8 (lookupL sE) (lookupL sL) := valCert_of_lists sEntOK sLeafOK

/-- 스모크 정리: 흑 0x0054, 백 0x000B 인 판에서 흑이 둘 차례면 흑이 진다.  (진술은 NoGo4.Spec 의 Loses 다.) -/
theorem smoke_value : Loses (toBoard 0x0054 0x000B) Color.black :=
  (table_value smokeCert 2 6 rfl 0x0054 0x000B true 0 (pos_of_okBoard (by decide +kernel))
    (by decide +kernel)).1 rfl

/-- 축소 표에서 만든 값 함수.  계산 불가 표시 없이 컴파일된다. -/
def smokeEval : Board → Color → Bool := evalBoardWith (lookupL sE)

/-- 커널이 사양의 판 (Pt → Cell) 위에서 값 함수를 계산한다. -/
theorem smoke_eval : smokeEval (toBoard 0x0054 0x000B) Color.black = false := by decide +kernel

#eval smokeEval (toBoard 0x0054 0x000B) Color.black

end Strong4Gate
