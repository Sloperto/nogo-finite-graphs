/-
NoGo4.Basic -- bitmask representation of the 4x4 board: validity, legal moves, D8 images.

Point p = 4 * row + column (0..15).  A set of stones is a 16-bit Nat mask; a board is (black mask b, white mask w).
The functions of this file are computed directly by the kernel in the certificate proofs (by decide +kernel).
They therefore call the Nat operations that the kernel accelerates with GMP directly, and all recursion is structural.
The equivalence with the specification is proved in NoGo4.Bridge.
-/
namespace NoGo4

scoped infixl:60 " .&. "  => Nat.land
scoped infixl:55 " .|. "  => Nat.lor
scoped infixl:58 " .^. "  => Nat.xor
scoped infixl:65 " .<<. " => Nat.shiftLeft
scoped infixl:65 " .>>. " => Nat.shiftRight

/-- Bit test: is bit i of x equal to 1? -/
def tb (x i : Nat) : Bool := Nat.beq ((x .>>. i) .&. 1) 1

/-- x is not 0. -/
def nz (x : Nat) : Bool := Nat.ble 1 x

/-- The mask of the point p. -/
def bit (p : Nat) : Nat := 1 .<<. p

/-- The number of points among 0..k-1 that belong to x. -/
def cnt (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bif tb x k then Nat.succ (cnt x k) else cnt x k

/-- All grid neighbours of the point set x. -/
def nbr (x : Nat) : Nat :=
  (((x .&. 0xEEEE) .>>. 1) .|. ((x .&. 0x7777) .<<. 1)) .|. ((x .>>. 4) .|. ((x .<<. 4) .&. 0xFFFF))

/-- Closes x under neighbours inside st (at most f rounds of fuel; 16 is enough). -/
def grow : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, st, x => bif Nat.beq (x .|. (nbr x .&. st)) x then x else grow f st (x .|. (nbr x .&. st))

/-- Every stone of st belongs to a group that has a liberty in the vacancy set e. -/
def alive (st e : Nat) : Bool := Nat.beq (grow 16 st (st .&. nbr e)) st

/-- A valid board: every group of both colours has a liberty. -/
def valid (b w : Nat) : Bool :=
  bif alive b (0xFFFF .^. (b .|. w)) then alive w (0xFFFF .^. (b .|. w)) else false

/-- The masks represent a board: they lie within 16 bits, are disjoint, and the board is valid. -/
def okBoard (b w : Nat) : Bool :=
  bif Nat.ble b 0xFFFF then
    bif Nat.ble w 0xFFFF then
      bif Nat.beq (b .&. w) 0 then valid b w else false
    else false
  else false

/-- The point p is vacant, and the board with a stone placed there (Black if black, White otherwise) is valid. -/
def legalAt (b w : Nat) (black : Bool) (p : Nat) : Bool :=
  bif nz ((b .|. w) .&. bit p) then false
  else bif black then valid (b .|. bit p) w else valid b (w .|. bit p)

/-- The mask of the legal moves among the points 0..k-1.  legalMask b w black 16 is the set of all legal moves. -/
def legalMask (b w : Nat) (black : Bool) : Nat → Nat
  | 0 => 0
  | p+1 => bif legalAt b w black p then legalMask b w black p .|. bit p else legalMask b w black p

/-! ### D8 symmetry -/

/-- Top-bottom reflection: row r -> 3 - r. -/
def flipV (x : Nat) : Nat :=
  (((x .&. 0x000F) .<<. 12) .|. ((x .&. 0x00F0) .<<. 4)) .|. (((x .>>. 4) .&. 0x00F0) .|. ((x .>>. 12) .&. 0x000F))

/-- Left-right reflection: column c -> 3 - c. -/
def flipH (x : Nat) : Nat :=
  (((x .&. 0x1111) .<<. 3) .|. ((x .&. 0x2222) .<<. 1)) .|. (((x .>>. 1) .&. 0x2222) .|. ((x .>>. 3) .&. 0x1111))

/-- Diagonal reflection: (r, c) -> (c, r).  The point 4r + c moves by 3 (c - r) places. -/
def transp (x : Nat) : Nat :=
  ((x .&. 0x8421) .|. (((x .&. 0x0842) .<<. 3) .|. ((x .>>. 3) .&. 0x0842)))
  .|. ((((x .&. 0x0084) .<<. 6) .|. ((x .>>. 6) .&. 0x0084)) .|. (((x .&. 0x0008) .<<. 9) .|. ((x .>>. 9) .&. 0x0008)))

/-- Rotation by 180 degrees: point p -> 15 - p.  (The composition of flipV and flipH.) -/
def rev16 (x : Nat) : Nat := flipH (flipV x)

/-- (b', w') is one of the eight D8 images of (b, w). -/
def d8Match (b w b' w' : Nat) : Bool :=
  let same (x y : Nat) : Bool := bif Nat.beq x b' then Nat.beq y w' else false
  bif same b w then true else
  bif same (flipV b) (flipV w) then true else
  bif same (flipH b) (flipH w) then true else
  bif same (rev16 b) (rev16 w) then true else
  bif same (transp b) (transp w) then true else
  bif same (flipV (transp b)) (flipV (transp w)) then true else
  bif same (flipH (transp b)) (flipH (transp w)) then true else
  same (rev16 (transp b)) (rev16 (transp w))

end NoGo4
