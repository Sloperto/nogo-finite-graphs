/-
NoGo4.StrongSpec -- specification of the strong solution of 4x4 NoGo.

This file imports only NoGo4.Spec.  Notions such as bitmasks, rank, T6, D8 or certificates do not occur here.
The meaning of the strong-solution theorems is fixed by reading NoGo4.Spec and this file alone.

  Reachable B c           : the board B with c to move is reached from the empty board (Black to move) by legal moves only.
  StrongValueCorrect val  : val states the outcome correctly at every reachable position
                            (if val B c = true the mover c wins, if it is false the mover c loses).

The form "a value function exists" (∃ val, ...) is not used: in classical logic it holds without any certificate.
The final theorem of the strong solution is StrongValueCorrect evalBoard for a concrete computable function evalBoard.
-/
import NoGo4.Spec
namespace NoGo4

/-- Reachable positions: from the empty board, Black first, the players alternately make legal moves only. -/
inductive Reachable : Board → Color → Prop where
  | init : Reachable emptyBoard Color.black
  | step {B : Board} {c : Color} {p : Pt} : Reachable B c → Legal B c p → Reachable (place B c p) c.opp

/-- The value function val is correct at every reachable position. -/
def StrongValueCorrect (val : Board → Color → Bool) : Prop :=
  ∀ B c, Reachable B c → (val B c = true → Wins B c) ∧ (val B c = false → Loses B c)

end NoGo4
