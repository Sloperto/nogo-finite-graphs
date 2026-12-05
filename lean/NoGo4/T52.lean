/-
NoGo4.T52 -- evaluator for T5.2 (one-player search): sigma = rotation by 180 degrees (point p -> 15 - p).

On a sigma-antisymmetric board (w = rev16 b, Black to move) it decides whether White wins by mirroring.
A state is determined by the black mask b alone (White = rev16 b).  A set of states is a Nat of 2^16 bits indexed by b;
the states are layered by the number of stones, so the expansion goes layer by layer.  For every state and every legal Black move q it checks directly that
  * the move is not a mirror atari (the group of the placed stone has exactly the one liberty sigma q), and
  * White's mirror reply sigma q is legal.
Soundness is proved in NoGo4.T52Sound.
-/
import NoGo4.Basic
namespace NoGo4

/-- Failure marker: a value larger than any set of states (fewer than 2^16 bits).
    It is irreducible so that the elaborator does not try to unfold 2^65536 (the kernel computes it as usual). -/
@[irreducible] def FAIL : Nat := Nat.pow 2 65536

/-- The number of the highest bit of x (hiBit x k 0 when x < 2^(2^k)).  Binary search in k steps.
    Nat.log2 is not accelerated in the kernel of Lean 4.35. -/
def hiBit (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j+1, acc =>
    bif nz (x .>>. Nat.add acc (Nat.pow 2 j)) then hiBit x j (Nat.add acc (Nat.pow 2 j)) else hiBit x j acc

/-- Mirror atari: after Black plays q, the group of that stone has exactly the one liberty sigma q = 15 - q. -/
def isMA (b q : Nat) : Bool :=
  Nat.beq (nbr (grow 16 (b .|. bit q) (bit q)) .&. (0xFFFF .^. ((b .|. bit q) .|. rev16 b))) (bit (Nat.sub 15 q))

/-- Expansion of the state b: looks at the legal Black moves among the points 0..k-1.  The result is the set of child states, or a value >= fl.
    The failure marker fl is a parameter: the soundness lemmas are proved for arbitrary fl, so that no closed
    large number (FAIL) occurs in the proof terms.  (In a definitional-equality check that involves free variables the kernel
    does not compute Nat.pow 2 65536 with GMP but unfolds it structurally.) -/
def expandState (fl b : Nat) : Nat → Nat
  | 0 => 0
  | q+1 =>
    bif nz ((b .|. rev16 b) .&. bit q) then expandState fl b q else
      bif valid (b .|. bit q) (rev16 b) then
        bif isMA b q then fl
        else bif valid (b .|. bit q) (rev16 b .|. bit (Nat.sub 15 q)) then
          expandState fl b q .|. bit (b .|. bit q)
        else fl
      else expandState fl b q

/-- The result of expanding all states of one layer F (the next layer, or a value >= fl).  fl if the fuel runs out. -/
def expandAll (fl : Nat) : Nat → Nat → Nat
  | 0, F => bif Nat.beq F 0 then 0 else fl
  | f+1, F =>
    bif Nat.beq F 0 then 0 else
      expandState fl (hiBit F 16 0) 16 .|. expandAll fl f (F .^. bit (hiBit F 16 0))

/-- Layer-by-layer expansion.  n is the fuel for expanding one layer. -/
def mirrorLevels (fl n : Nat) : Nat → Nat → Bool
  | 0, F => Nat.beq F 0
  | f+1, F =>
    bif Nat.beq F 0 then true else
      bif Nat.ble fl (expandAll fl n F) then false else mirrorLevels fl n f (expandAll fl n F)

/-- T5.2 (rot180): (b, w) is a valid board, w = rev16 b, and mirroring works on the whole mirror reachable set. -/
def t52MirrorWins (b w : Nat) : Bool :=
  bif okBoard b w then
    bif Nat.beq (rev16 b) w then mirrorLevels FAIL 2048 9 (bit b) else false
  else false

end NoGo4
