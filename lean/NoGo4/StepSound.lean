/-
NoGo4.StepSound -- 증명서 노드의 1-ply 조합 정리.   (Stage 1a)

증명서의 노드는 백 결정 노드다: 판 (b, w), 백 차례.  백이 v 에 두고, 흑의 모든 합법 응수 q 뒤의 판에서
다시 백이 이기면 (T6 단말이거나, 이미 증명된 하위 노드의 D8 상이면) 이 노드에서 백이 이긴다.

  step_sound     : 기본 정리 (점은 Pt).
  node_of_edges  : Stage 1b 가 쓰는 꼴 (점은 Nat, 응수마다 EdgeOK).
  edge_of_node   : 응수 뒤의 판이 하위 노드의 판의 D8 상이다.
  edge_illegal   : 합법이 아닌 응수.
  node_of_t52    : 백의 수 직후의 판이 T5.2 단말이다.
  root_of_edges  : 빈 판 (흑 차례) 에서 흑이 진다 = WeakSolution4x4.
T6 단말에 대한 래퍼 (node_of_t6, edge_of_t6) 는 NoGo4.T6Sound 뒤에 NoGo4.Cert 에 둔다.
-/
import NoGo4.T52Sound
namespace NoGo4

/-- 백 차례의 판 (b, w) 에서 백이 이긴다. -/
abbrev WhiteWins (b w : Nat) : Prop := Wins (toBoard b w) Color.white

theorem legalAt_empty {b w : Nat} {blk : Bool} {p : Nat} (h : legalAt b w blk p = true) :
    (b ||| w).testBit p = false := by
  rw [legalAt_eq, Bool.and_eq_true] at h
  simpa using h.1

theorem legalAt_valid {b w : Nat} {blk : Bool} {p : Nat} (h : legalAt b w blk p = true) :
    valid (putM b w blk p).1 (putM b w blk p).2 = true := by
  rw [legalAt_eq, Bool.and_eq_true] at h
  exact h.2

/-- 1-ply 조합 정리: 백의 수 v 가 합법이고, 흑의 모든 합법 응수 q 뒤의 판에서 백이 이기면,
    이 판에서 백이 이긴다. -/
theorem step_sound {b w : Nat} (hok : OkM b w) (v : Pt)
    (hleg : legalAt b w false v.val = true)
    (hall : ∀ q : Pt, legalAt b (w ||| bit v.val) true q.val = true →
        Wins (toBoard (b ||| bit q.val) (w ||| bit v.val)) Color.white) :
    Wins (toBoard b w) Color.white := by
  have hL : Legal (toBoard b w) Color.white v := (legalAt_iff hok false v).1 hleg
  have hemp : (b ||| w).testBit v.val = false := legalAt_empty hleg
  have hok1 : OkM b (w ||| bit v.val) := hok.put false v.isLt hemp
  have hB1 : place (toBoard b w) Color.white v = toBoard b (w ||| bit v.val) :=
    (toBoard_put false hemp).symm
  refine Wins.intro v hL ?_
  rw [hB1]
  refine Loses.intro (fun q hq => ?_)
  have hq' : legalAt b (w ||| bit v.val) true q.val = true := (legalAt_iff hok1 true q).2 hq
  have hemp2 : (b ||| (w ||| bit v.val)).testBit q.val = false := legalAt_empty hq'
  have hB2 : place (toBoard b (w ||| bit v.val)) Color.black q
      = toBoard (b ||| bit q.val) (w ||| bit v.val) := (toBoard_put true hemp2).symm
  have hgoal : Wins (place (toBoard b (w ||| bit v.val)) Color.black q) Color.white := by
    rw [hB2]; exact hall q hq'
  exact hgoal

/-! ### Stage 1b 가 쓰는 꼴 -/

/-- 흑 차례의 판 (qb, qw) 에서 흑의 응수 q 가 처리됐다: q 가 합법이면 그 뒤의 판에서 백이 이긴다. -/
def EdgeOK (qb qw q : Nat) : Prop := legalAt qb qw true q = true → WhiteWins (qb ||| bit q) qw

/-- 전개 노드: 백의 수 v 가 합법이고 흑의 응수 16개가 모두 처리됐다. -/
theorem node_of_edges {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (hall : ∀ q, q < 16 → EdgeOK b (w ||| bit v) q) :
    WhiteWins b w :=
  step_sound (okBoard_iff.1 hok).1 ⟨v, hv⟩ hleg (fun q hq => hall q.val q.isLt hq)

/-- 합법이 아닌 응수는 처리할 것이 없다. -/
theorem edge_illegal {qb qw q : Nat} (h : legalAt qb qw true q = false) : EdgeOK qb qw q := by
  intro hl; rw [h] at hl; cases hl

/-- 응수 뒤의 판이, 이미 백 승이 증명된 노드 (tb, tw) 의 D8 상이다. -/
theorem edge_of_node {qb qw q tb tw : Nat} (hm : d8Match (qb ||| bit q) qw tb tw = true)
    (hw : WhiteWins tb tw) : EdgeOK qb qw q :=
  fun _ => (d8_wins_iff hm Color.white).2 hw

/-- 16개 점 전부에 대한 성질을 점마다 하나씩 받아 모은다. -/
theorem forall16 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ q, q < 16 → P q := by
  intro q hq
  rcases cases16 hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

/-- 백의 수 직후의 판에서 (흑 차례) 흑이 지면, 그 전의 판에서 백이 이긴다. -/
theorem node_of_loses {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (hl : Loses (toBoard b (w ||| bit v)) Color.black) :
    WhiteWins b w := by
  have hokM := (okBoard_iff.1 hok).1
  have hL : Legal (toBoard b w) Color.white ⟨v, hv⟩ := (legalAt_iff hokM false ⟨v, hv⟩).1 hleg
  have hB1 : place (toBoard b w) Color.white ⟨v, hv⟩ = toBoard b (w ||| bit v) :=
    (toBoard_put (p := ⟨v, hv⟩) false (legalAt_empty hleg)).symm
  refine Wins.intro ⟨v, hv⟩ hL ?_
  rw [hB1]
  exact hl

/-- T5.2 단말 노드: 백의 수 v 직후의 판이 T5.2 를 통과한다. -/
theorem node_of_t52 {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (h : t52MirrorWins b (w ||| bit v) = true) :
    WhiteWins b w :=
  node_of_loses hok hv hleg (t52MirrorWins_sound h)

/-- 빈 판은 toBoard 0 0 이다. -/
theorem emptyBoard_eq : emptyBoard = toBoard 0 0 := by
  funext p
  unfold emptyBoard toBoard
  simp

/-- 루트: 빈 판에서 흑의 첫수 16개가 모두 처리됐으면, 빈 판 (흑 차례) 에서 흑이 진다. -/
theorem root_of_edges (hall : ∀ q, q < 16 → EdgeOK 0 0 q) : WeakSolution4x4 := by
  unfold WeakSolution4x4 BlackLoses
  rw [emptyBoard_eq]
  have hok : OkM 0 0 := ⟨by decide, by decide, by decide⟩
  refine Loses.intro (fun q hq => ?_)
  have hq' : legalAt 0 0 true q.val = true := (legalAt_iff hok true q).2 hq
  have hB : place (toBoard 0 0) Color.black q = toBoard (0 ||| bit q.val) 0 :=
    (toBoard_put true (legalAt_empty hq')).symm
  have hgoal : Wins (place (toBoard 0 0) Color.black q) Color.white := by
    rw [hB]; exact hall q.val q.isLt hq'
  exact hgoal

end NoGo4
