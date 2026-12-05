/-
NoGo4.Spec -- specification of the rules of 4x4 NoGo.

This file imports no other file.  Notions such as bitmasks, T6, T5.2, D8 or certificates do not occur here.
The meaning of the final theorems is fixed by reading this file alone.

Rules (NoGo): two players alternately place one stone of their own colour on a vacant point.  A move after
which some group has no liberty (no adjacent vacant point) is not allowed (no capture, no suicide).  There is no pass.  The player who cannot move loses.
-/
namespace NoGo4

/-- A point of the 4x4 board.  The point with number p lies in row p / 4 and column p % 4. -/
abbrev Pt := Fin 16

/-- The state of a point. -/
inductive Cell where
  | empty
  | black
  | white
  deriving DecidableEq

/-- The colour of a stone (= a player). -/
inductive Color where
  | black
  | white
  deriving DecidableEq

/-- The opposite colour. -/
def Color.opp : Color → Color
  | .black => .white
  | .white => .black

/-- The state of a point that carries a stone of this colour. -/
def Color.stone : Color → Cell
  | .black => .black
  | .white => .white

/-- A board: one state for every point. -/
abbrev Board := Pt → Cell

/-- 4-neighbours: the numbers differ by 1 within one row (left/right), or they differ by 4 (up/down). -/
def Adj (p q : Pt) : Prop :=
  (p.val / 4 = q.val / 4 ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨ p.val + 4 = q.val ∨ q.val + 4 = p.val

/-- From p one reaches q by steps to neighbours that have the same state as p.  (If p is a stone: q is a stone of the group of p.) -/
inductive Conn (B : Board) : Pt → Pt → Prop where
  | refl (p : Pt) : Conn B p p
  | step {p q r : Pt} : Conn B p q → Adj q r → B r = B p → Conn B p r

/-- The group of p has a liberty: some stone q of the group has an adjacent vacant point r. -/
def HasLiberty (B : Board) (p : Pt) : Prop :=
  ∃ q r, Conn B p q ∧ Adj q r ∧ B r = Cell.empty

/-- A valid board: every stone belongs to a group with a liberty. -/
def Valid (B : Board) : Prop :=
  ∀ p, B p ≠ Cell.empty → HasLiberty B p

/-- The board with a stone of colour c placed on the point p. -/
def place (B : Board) (c : Color) (p : Pt) : Board :=
  fun q => if q = p then c.stone else B q

/-- A legal move: p is vacant and the board with the stone placed is valid. -/
def Legal (B : Board) (c : Color) (p : Pt) : Prop :=
  B p = Cell.empty ∧ Valid (place B c p)

mutual
  /-- `Wins B c`: on the board B with c to move, c wins (after some legal move the opponent loses). -/
  inductive Wins : Board → Color → Prop where
    | intro {B : Board} {c : Color} (p : Pt) : Legal B c p → Loses (place B c p) c.opp → Wins B c
  /-- `Loses B c`: on the board B with c to move, c loses (after every legal move the opponent wins).
      A player without a legal move loses. -/
  inductive Loses : Board → Color → Prop where
    | intro {B : Board} {c : Color} : (∀ p, Legal B c p → Wins (place B c p) c.opp) → Loses B c
end

/-- The empty board. -/
def emptyBoard : Board := fun _ => Cell.empty

/-- On the board B with Black to move, Black loses (= White wins after every legal move of Black). -/
def BlackLoses (B : Board) : Prop := Loses B Color.black

/-- The weak solution: on the empty 4x4 board Black, who moves first, loses. -/
def WeakSolution4x4 : Prop := BlackLoses emptyBoard

end NoGo4
