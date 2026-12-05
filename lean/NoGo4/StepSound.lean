/-
NoGo4.StepSound -- one-ply composition theorems for certificate nodes.

A node of the certificate is a White decision node: a board (b, w) with White to move.  If White plays v and White wins again
on the board after every legal Black reply q (a T6 terminal, or a D8 image of a lower node already proved), then White wins at this node.

  step_sound     : the basic theorem (points are Pt).
  node_of_edges  : the form used by the weak solution (points are Nat, one EdgeOK per reply).
  edge_of_node   : the board after the reply is a D8 image of the board of a lower node.
  edge_illegal   : a reply that is not legal.
  node_of_t52    : the board right after White's move is a T5.2 terminal.
  root_of_edges  : on the empty board (Black to move) Black loses = WeakSolution4x4.
The wrappers for T6 terminals (node_of_t6, edge_of_t6) are in NoGo4.Cert, after NoGo4.T6Sound.
-/
import NoGo4.T52Sound
namespace NoGo4

/-- White wins on the board (b, w) with White to move. -/
abbrev WhiteWins (b w : Nat) : Prop := Wins (toBoard b w) Color.white

theorem legalAt_empty {b w : Nat} {blk : Bool} {p : Nat} (h : legalAt b w blk p = true) :
    (b ||| w).testBit p = false := by
  rw [legalAt_eq, Bool.and_eq_true] at h
  simpa using h.1

theorem legalAt_valid {b w : Nat} {blk : Bool} {p : Nat} (h : legalAt b w blk p = true) :
    valid (putM b w blk p).1 (putM b w blk p).2 = true := by
  rw [legalAt_eq, Bool.and_eq_true] at h
  exact h.2

/-- One-ply composition theorem: if White's move v is legal and White wins on the board after every legal Black reply q,
    then White wins on this board. -/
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

/-! ### The form used by the weak solution -/

/-- On the board (qb, qw) with Black to move, the Black reply q is settled: if q is legal, White wins on the board after it. -/
def EdgeOK (qb qw q : Nat) : Prop := legalAt qb qw true q = true → WhiteWins (qb ||| bit q) qw

/-- Expanded node: White's move v is legal and all 16 Black replies are settled. -/
theorem node_of_edges {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (hall : ∀ q, q < 16 → EdgeOK b (w ||| bit v) q) :
    WhiteWins b w :=
  step_sound (okBoard_iff.1 hok).1 ⟨v, hv⟩ hleg (fun q hq => hall q.val q.isLt hq)

/-- A reply that is not legal needs nothing. -/
theorem edge_illegal {qb qw q : Nat} (h : legalAt qb qw true q = false) : EdgeOK qb qw q := by
  intro hl; rw [h] at hl; cases hl

/-- The board after the reply is a D8 image of a node (tb, tw) for which a White win is already proved. -/
theorem edge_of_node {qb qw q tb tw : Nat} (hm : d8Match (qb ||| bit q) qw tb tw = true)
    (hw : WhiteWins tb tw) : EdgeOK qb qw q :=
  fun _ => (d8_wins_iff hm Color.white).2 hw

/-- Collects a property of all 16 points from one hypothesis per point. -/
theorem forall16 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ q, q < 16 → P q := by
  intro q hq
  rcases cases16 hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

/-- If Black loses on the board right after White's move (Black to move), then White wins on the board before it. -/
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

/-- T5.2 terminal node: the board right after White's move v passes T5.2. -/
theorem node_of_t52 {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (h : t52MirrorWins b (w ||| bit v) = true) :
    WhiteWins b w :=
  node_of_loses hok hv hleg (t52MirrorWins_sound h)

/-- The empty board is toBoard 0 0. -/
theorem emptyBoard_eq : emptyBoard = toBoard 0 0 := by
  funext p
  unfold emptyBoard toBoard
  simp

/-- Root: if all 16 first moves of Black on the empty board are settled, then Black loses on the empty board (Black to move). -/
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
