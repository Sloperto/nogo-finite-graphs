/-
NoGo4.T6 -- the T6 evaluator: a scalar version (board coordinates) and a bit-parallel version (compressed coordinates).

Notation
  st     stone mask of one colour,  e = mask of the vacant points,  A = mask of the active points (vacant points legal for at least one colour)
  libs p   the liberty set of the group of the stone p
  supp v   the support set of the vacant point v: the grid neighbours of v and all liberties of the groups that have v as a liberty
  pattern  (C_black, C_white): the stones placed additionally on active points.  Disjoint.

Static validity (one colour: new stones C of that colour, new stones D of the other colour)
  (V1) For every group whose liberties are all active points (a false group), its liberties are not all covered by D.
  (V2) Every stone of C lives.  The set of living stones is the closure under:
         v is a stone of C, and supp v contains an inactive vacant point (tOf) or a vacant active point (seed);
         v is a stone of C, and some active point of supp v is a stone that already lives (propagation).
  NoGo4.T6Sound proves "(V1) and (V2)  <->  the board with the additional stones is valid".

The scalar version (loseS) recurses with the pattern held as board masks (cb, cw).  It connects directly to the specification.
The bit-parallel version (loseAt) renumbers the active points as 0..n-1 (sel), and represents a pattern (C_black, C_white)
by the number idx = C_black + 256 * C_white (16 bits) and a set of patterns by one Nat of 2^16 bits.
The kernel computes the bit-parallel version.  That the two versions give the same value is also proved in NoGo4.T6Sound.

The functions of the bit-parallel version take as parameters "the universe U" and "the set km k of the numbers whose bit k is 1".
The equivalence is proved for arbitrary (U, km), so that no closed large number (such as 2^65536 - 1) occurs in the proof terms.
-/
import NoGo4.Basic
namespace NoGo4

/-! ### Iteration -/

def orUpto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => orUpto f k .|. f k

def andUpto (U : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => U
  | k+1 => andUpto U f k .&. f k

def allUpto (g : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => bif g k then allUpto g k else false

/-- Applies F r times. -/
def itn (F : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | r+1, x => itn F r (F x)

/-! ### Active points and the board-level signature -/

/-- Active points: the points legal for at least one colour. -/
def activeMask (b w : Nat) : Nat := legalMask b w true 16 .|. legalMask b w false 16

/-- The liberty set of the group of the stone p. -/
def libs (st e p : Nat) : Nat := nbr (grow 16 st (bit p)) .&. e

/-- The support set of the point v. -/
def supp (st e v : Nat) : Nat :=
  nbr (bit v) .|. orUpto (fun p => bif tb st p then (bif tb (libs st e p) v then libs st e p else 0) else 0) 16

/-- supp v contains an inactive vacant point (that point stays vacant to the end). -/
def tOf (st e A v : Nat) : Bool := nz ((supp st e v .&. e) .&. (0xFFFF .^. A))

/-- The active points of supp v. -/
def sOf (st e A v : Nat) : Nat := supp st e v .&. A

/-- The group of the stone p is a false group: all its liberties are active points. -/
def recFalse (st e A p : Nat) : Bool := Nat.beq (libs st e p .&. (0xFFFF .^. A)) 0

/-! ### Scalar version: static validity -/

def v1S (st e A D : Nat) : Bool :=
  allUpto (fun p => bif tb st p then
      (bif recFalse st e A p then nz (libs st e p .&. (0xFFFF .^. D)) else true) else true) 16

def seedS (st e A C occ : Nat) : Nat :=
  orUpto (fun v => bif tb C v then
      (bif tOf st e A v then bit v else bif nz (sOf st e A v .&. (0xFFFF .^. occ)) then bit v else 0) else 0) 16

def stepS (st e A C X : Nat) : Nat :=
  X .|. orUpto (fun v => bif tb C v then (bif nz (sOf st e A v .&. X) then bit v else 0) else 0) 16

/-- (V2).  Seven rounds of propagation: with at most 8 stones the closure is reached. -/
def v2S (st e A C occ : Nat) : Bool := Nat.beq (itn (stepS st e A C) 7 (seedS st e A C occ)) C

def vColS (st e A C D : Nat) : Bool := bif v1S st e A D then v2S st e A C (C .|. D) else false

/-- Static validity of the pattern (cb, cw). -/
def validS (b w A cb cw : Nat) : Bool :=
  bif vColS b (0xFFFF .^. (b .|. w)) A cb cw then vColS w (0xFFFF .^. (b .|. w)) A cw cb else false

/-! ### Scalar version: minimax on the active points -/

/-- The pattern (cb, cw) is valid and the side to move there (Black if blk) loses.  Fuel = number of vacant active points left. -/
def loseS (b w A : Nat) : Nat → Bool → Nat → Nat → Bool
  | 0, _, cb, cw => validS b w A cb cw
  | f+1, blk, cb, cw =>
    bif validS b w A cb cw then
      allUpto (fun p => bif tb A p then
          (bif tb (cb .|. cw) p then true
           else bif blk then !(loseS b w A f false (cb .|. bit p) cw)
                else !(loseS b w A f true cb (cw .|. bit p))) else true) 16
    else false

/-- Scalar T6: there are at most 8 active points and the mover loses. -/
def t6MoverLosesS (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    loseS b w (activeMask b w) (cnt (activeMask b w) 16) blk 0 0
  else false

/-- Scalar T6: there are at most 8 active points and the mover does not lose. -/
def t6MoverWinsS (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    !(loseS b w (activeMask b w) (cnt (activeMask b w) 16) blk 0 0)
  else false

/-! ### Bit-parallel version: renumbering -/

/-- The i-th active point (in increasing order, from 0) among the points 0..k-1.  0 if there is none. -/
def sel (A : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => bif tb A k then (bif Nat.beq i (cnt A k) then k else sel A k i) else sel A k i

/-! ### Bit-parallel version: static validity -/

/-- The patterns in which the vertex v is vacant. -/
def freeM (U : Nat) (km : Nat → Nat) (v : Nat) : Nat := (U .^. km v) .&. (U .^. km (Nat.add 8 v))

/-- The patterns violating (V1): the liberties of some false group are all covered by stones of the other colour (bits offO..). -/
def inv1P (U : Nat) (km : Nat → Nat) (st e A offO n : Nat) : Nat :=
  orUpto (fun p => bif tb st p then
      (bif recFalse st e A p then
        andUpto U (fun v => bif tb (libs st e p) (sel A 16 v) then km (Nat.add offO v) else U) n
       else 0) else 0) 16

/-- aliveP r v: the patterns in which the vertex v is a stone of this colour (bits off..) and lives within r rounds of propagation. -/
def aliveP (U : Nat) (km : Nat → Nat) (st e A off n : Nat) : Nat → Nat → Nat
  | 0, v => km (Nat.add off v) .&.
      (bif tOf st e A (sel A 16 v) then U
       else orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u) then freeM U km u else 0) n)
  | r+1, v => aliveP U km st e A off n r v .|.
      (km (Nat.add off v) .&.
        orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u)
                         then aliveP U km st e A off n r u else 0) n)

/-- The patterns satisfying (V1) and (V2) for one colour. -/
def vColP (U : Nat) (km : Nat → Nat) (st e A off offO n : Nat) : Nat :=
  (U .^. inv1P U km st e A offO n) .&.
    andUpto U (fun v => (U .^. km (Nat.add off v)) .|. aliveP U km st e A off n 7 v) n

/-- The statically valid patterns. -/
def validP (U : Nat) (km : Nat → Nat) (b w A n : Nat) : Nat :=
  vColP U km b (0xFFFF .^. (b .|. w)) A 0 8 n .&. vColP U km w (0xFFFF .^. (b .|. w)) A 8 0 n

/-! ### Bit-parallel version: level-by-level computation -/

def offOf (blk : Bool) : Nat := bif blk then 0 else 8

/-- All patterns obtained from a pattern of R by placing one more stone of the colour at off on a vacant vertex. -/
def reachNext (U : Nat) (km : Nat → Nat) (R off n : Nat) : Nat :=
  orUpto (fun v => (R .&. freeM U km v) .<<. Nat.pow 2 (Nat.add off v)) n

/-- The patterns obtained by removing one stone of the colour at off (= the patterns that can enter L by one move). -/
def shadow (km : Nat → Nat) (L off n : Nat) : Nat :=
  orUpto (fun v => (L .&. km (Nat.add off v)) .>>. Nat.pow 2 (Nat.add off v)) n

/-- The patterns of R that are valid and in which the side to move (Black if blk) loses.  Fuel = number of vacant vertices left. -/
def loseAt (U : Nat) (km : Nat → Nat) (VALID n : Nat) : Nat → Bool → Nat → Nat
  | 0, _, R => VALID .&. R
  | f+1, blk, R =>
    (VALID .&. R) .&.
      (U .^. shadow km (loseAt U km VALID n f (!blk) (reachNext U km R (offOf blk) n)) (offOf blk) n)

/-- Does the root pattern (the empty pattern, number 0) belong to the losing set? -/
def rootP (U : Nat) (km : Nat → Nat) (b w A n : Nat) (blk : Bool) : Bool :=
  tb (loseAt U km (validP U km b w A n) n n blk 1) 0

/-! ### Constants -/

/-- The set of all numbers 0..2^m-1. -/
def allBelow (m : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.pow 2 m)) 1

/-- The numbers among 0..2^m-1 whose bit k is 1.  (Construction by doubling.) -/
def kmB (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => bif Nat.beq m k then allBelow m .<<. Nat.pow 2 m
           else kmB k m .|. (kmB k m .<<. Nat.pow 2 m)

/-- The set of all 16-bit numbers.  Irreducible so that the elaborator does not unfold it (the kernel computes it as usual). -/
@[irreducible] def U16 : Nat := allBelow 16

/-- The 16-bit numbers whose bit k is 1. -/
@[irreducible] def Km (k : Nat) : Nat := kmB k 16

/-! ### T6 (the version computed by the kernel) -/

/-- T6: there are at most 8 active points and the mover loses. -/
def t6MoverLoses (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    rootP U16 Km b w (activeMask b w) (cnt (activeMask b w) 16) blk
  else false

/-- T6: there are at most 8 active points and the mover does not lose (on a valid board the mover wins). -/
def t6MoverWins (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    !(rootP U16 Km b w (activeMask b w) (cnt (activeMask b w) 16) blk)
  else false

end NoGo4
