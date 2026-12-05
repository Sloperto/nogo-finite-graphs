/-
NoGo4.T6Sound -- soundness of the T6 evaluator.

It joins two steps.
  Step 1 (NoGo4.T6Static, NoGo4.T6Game): the scalar T6 is sound for Wins / Loses of the specification.
      static validity theorem      validS_eq           : validS b w A cb cw = valid (b ||| cb) (w ||| cw)
      rule for 8 active vacancies  loseS_sound         : the minimax on the active points agrees with the outcome of the specification
      conclusion                   t6MoverLosesS_sound, t6MoverWinsS_sound
  Step 2 (NoGo4.T6Bits): the bit-parallel T6 (the version computed by the kernel) gives the same value as the scalar T6.
      t6MoverLoses_eq, t6MoverWins_eq

The hypothesis okBoard b w = true says "(b, w) are 16-bit masks, disjoint, and the board is valid" (okBoard_iff).
-/
import NoGo4.T6Bits
namespace NoGo4

/-- Soundness of T6 (mover loses): if the evaluator is true on the valid board (b, w), the side to move (Black if blk) loses. -/
theorem t6MoverLoses_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverLoses b w blk = true) : Loses (toBoard b w) (col blk) :=
  t6MoverLosesS_sound hok (by rw [← t6MoverLoses_eq]; exact h)

/-- Soundness of T6 (mover wins): if the evaluator is true on the valid board (b, w), the side to move (Black if blk) wins. -/
theorem t6MoverWins_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverWins b w blk = true) : Wins (toBoard b w) (col blk) :=
  t6MoverWinsS_sound hok (by rw [← t6MoverWins_eq]; exact h)

/-- The same theorems stated with Valid of the specification. -/
theorem t6MoverLoses_sound' {b w : Nat} {blk : Bool} (hM : OkM b w) (hv : Valid (toBoard b w))
    (h : t6MoverLoses b w blk = true) : Loses (toBoard b w) (col blk) :=
  t6MoverLoses_sound (okBoard_iff.2 ⟨hM, (valid_iff hM).2 hv⟩) h

theorem t6MoverWins_sound' {b w : Nat} {blk : Bool} (hM : OkM b w) (hv : Valid (toBoard b w))
    (h : t6MoverWins b w blk = true) : Wins (toBoard b w) (col blk) :=
  t6MoverWins_sound (okBoard_iff.2 ⟨hM, (valid_iff hM).2 hv⟩) h

end NoGo4
