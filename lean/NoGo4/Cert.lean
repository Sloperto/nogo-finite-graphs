/-
NoGo4.Cert -- wrappers that turn certificate nodes into theorems (including T6 terminals).

The weak solution (Weak4/) has one theorem per node (win_Nxxxx : WhiteWins b w).
  T6 terminal     : node_of_t6
  T5.2 terminal   : node_of_t52                      (NoGo4.StepSound)
  expanded node   : node_of_edges' + forall16, and edge_of_node / edge_of_t6 / edge_illegal for each reply
  root            : root_of_edges                    (NoGo4.StepSound)
All conditions on the board are Bool equations and are closed by decide +kernel.
-/
import NoGo4.T6Sound
import NoGo4.StepSound
namespace NoGo4

/-- If White's move v is legal, the masks after it are again a valid board. -/
theorem okBoard_after {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) : okBoard b (w ||| bit v) = true :=
  okBoard_iff.2 ⟨(okBoard_iff.1 hok).1.put false hv (legalAt_empty hleg), legalAt_valid hleg⟩

/-- T6 terminal node: on the board right after White's move v (Black to move) T6 decides that Black loses. -/
theorem node_of_t6 {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (h : t6MoverLoses b (w ||| bit v) true = true) :
    WhiteWins b w :=
  node_of_loses hok hv hleg (t6MoverLoses_sound (okBoard_after hok hv hleg) h)

/-- A reply closed by T6: on the board after the Black reply q (White to move) T6 decides that White wins. -/
theorem edge_of_t6 {qb qw q : Nat} (hokq : okBoard qb qw = true) (hq : q < 16)
    (h : t6MoverWins (qb ||| bit q) qw false = true) : EdgeOK qb qw q := by
  intro hleg
  have hok1 : okBoard (qb ||| bit q) qw = true :=
    okBoard_iff.2 ⟨(okBoard_iff.1 hokq).1.put true hq (legalAt_empty hleg), legalAt_valid hleg⟩
  exact t6MoverWins_sound hok1 h

/-- Expanded node (in a form where the replies may use that the board right after White's move is valid). -/
theorem node_of_edges' {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true)
    (hall : okBoard b (w ||| bit v) = true → ∀ q, q < 16 → EdgeOK b (w ||| bit v) q) :
    WhiteWins b w :=
  node_of_edges hok hv hleg (hall (okBoard_after hok hv hleg))

end NoGo4
