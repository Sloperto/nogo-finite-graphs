/-
Strong4.Main -- 4x4 강해결의 최종 정리.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Table
import Strong4.Lemmas
import Strong4.A.E0
import Strong4.A.E1
import Strong4.A.E2
import Strong4.A.E3
import Strong4.A.E4
import Strong4.A.E5
import Strong4.A.E6
import Strong4.A.E7
import Strong4.A.L6
import Strong4.A.L7
import Strong4.A.L8
namespace Strong4
open NoGo4

/-- 표 E 의 모든 엔트리가 값 인증과 도달 닫힘 검사를 통과한다. -/
theorem entOK : EntOK E L 0 E :=
  (entOK_cons' (D := ED1) (LD := Dir.empty) (fun _ => rfl) (fun _ => rfl) AE0
    (entOK_cons' (D := ED2) (LD := Dir.empty) (fun _ => rfl) (fun _ => rfl) AE1
    (entOK_cons' (D := ED3) (LD := Dir.empty) (fun _ => rfl) (fun _ => rfl) AE2
    (entOK_cons' (D := ED4) (LD := Dir.empty) (fun _ => rfl) (fun _ => rfl) AE3
    (entOK_cons' (D := ED5) (LD := Dir.empty) (fun _ => rfl) (fun _ => rfl) AE4
    (entOK_cons' (D := ED6) (LD := LD6) (fun _ => rfl) (fun _ => rfl) AE5
    (entOK_cons' (D := ED7) (LD := LD7) (fun _ => rfl) (fun _ => rfl) AE6
    (entOK_cons' (D := Dir.empty) (LD := LD8) (fun _ => rfl) (fun _ => rfl) AE7
    EntOK.nil))))))))

/-- 표 L 의 모든 T6 단말이 T6 평가를 통과한다. -/
theorem leafOK : LeafOK L :=
  (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons (Dir.empty_allP _) (LeafOK.cons AL6 (LeafOK.cons AL7 (LeafOK.cons AL8 LeafOK.nil)))))))))

/-- 빈 판 (흑 차례) 이 표 E 에 있다. -/
theorem root : (lookupL E 0 (canonKey 0 0 true)).isSome = true := by decide +kernel

end Strong4

/-- 4x4 NoGo 강해결: 빈 판에서 도달 가능한 모든 국면에서 Strong4.evalBoard 가 승패를 옳게 말한다. -/
theorem nogo4x4_strong_solution : NoGo4.StrongValueCorrect Strong4.evalBoard :=
  NoGo4.strong_of_lists Strong4.entOK Strong4.leafOK Strong4.root

/-- 모든 도달 국면의 모든 합법수의 표지: 둔 뒤 상대가 지는 수인 것과 값 함수가 false 인 것은 같다. -/
theorem nogo4x4_strong_move_label {B : NoGo4.Board} {c : NoGo4.Color} {p : NoGo4.Pt}
    (hR : NoGo4.Reachable B c) (hL : NoGo4.Legal B c p) :
    Strong4.evalBoard (NoGo4.place B c p) c.opp = false ↔ NoGo4.Loses (NoGo4.place B c p) c.opp :=
  NoGo4.move_label nogo4x4_strong_solution hR hL

/-- 빈 판에서 먼저 두는 흑의 값은 패 (커널이 값 함수를 계산한다). -/
theorem nogo4x4_empty_eval : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false := by decide +kernel
