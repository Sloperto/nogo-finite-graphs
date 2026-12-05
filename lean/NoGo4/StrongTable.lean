/-
NoGo4.StrongTable -- look-up structures, entry checks and the value function of the strong solution.

  Tr, Dir            : the binary search tree of one shard, and the directory that splits the shards by key intervals
  entryCheck         : the check of one table entry (value certification + closure of the reachable set).  Computed by the kernel.
  leafCheck          : the check of one T6 terminal (T6 evaluation).  Computed by the kernel.
  evalMask           : the value function on masks.  T6 if |A| <= 8, the table otherwise.
  evalBoardWith lk   : the value function on boards of the specification (computable).  lk is the look-up function of the table.

Table values: 0 = the side to move loses, m + 1 = the side to move wins (after playing the point m the opponent loses).
Terminal values: 0 = the side to move loses, anything else = it wins.
A look-up function has the form lk r k: r is the number of stones (rank), k is the canonical key.
-/
import NoGo4.D8Canon
namespace NoGo4

/-! ### Look-up structures -/

/-- One shard: a binary search tree ordered by key.  (Soundness does not depend on the order:
    whatever find returns is a (key, value) pair that really is in the tree.) -/
inductive Tr where
  | leaf : Tr
  | node (l : Tr) (k v : Nat) (r : Tr) : Tr

def Tr.find : Tr → Nat → Option Nat
  | .leaf, _ => none
  | .node l k v r, x =>
    bif Nat.beq x k then some v else bif Nat.ble k x then r.find x else l.find x

/-- Every (key, value) pair of the tree passes the check p. -/
def Tr.all (p : Nat → Nat → Bool) : Tr → Bool
  | .leaf => true
  | .node l k v r => bif p k v then (bif l.all p then r.all p else false) else false

/-- Directory: left if the key is below k, right otherwise. -/
inductive Dir where
  | shard (t : Tr) : Dir
  | split (l : Dir) (k : Nat) (r : Dir) : Dir

def Dir.find : Dir → Nat → Option Nat
  | .shard t, x => t.find x
  | .split l k r, x => bif Nat.ble k x then r.find x else l.find x

/-- Every shard of the directory satisfies P. -/
def Dir.AllP (P : Tr → Prop) : Dir → Prop
  | .shard t => P t
  | .split l _ r => l.AllP P ∧ r.AllP P

theorem Tr.find_all {p : Nat → Nat → Bool} : ∀ {t : Tr} {x v : Nat},
    t.find x = some v → t.all p = true → p x v = true
  | .leaf, x, v, h, _ => by unfold Tr.find at h; cases h
  | .node l k v' r, x, v, h, ha => by
    unfold Tr.find at h
    unfold Tr.all at ha
    obtain ⟨h1, h2⟩ := cond_false_split ha
    obtain ⟨h3, h4⟩ := cond_false_split h2
    cases hx : Nat.beq x k with
    | true =>
      rw [hx] at h
      have e : x = k := beq_true_iff.1 hx
      have e2 : v' = v := by simpa using h
      rw [e, ← e2]; exact h1
    | false =>
      rw [hx] at h
      cases hk : Nat.ble k x with
      | true => rw [hk] at h; exact Tr.find_all h h4
      | false => rw [hk] at h; exact Tr.find_all h h3

theorem Dir.find_all {p : Nat → Nat → Bool} : ∀ {d : Dir} {x v : Nat},
    d.find x = some v → d.AllP (fun t => t.all p = true) → p x v = true
  | .shard t, x, v, h, ha => Tr.find_all (by unfold Dir.find at h; exact h) (by unfold Dir.AllP at ha; exact ha)
  | .split l k r, x, v, h, ha => by
    unfold Dir.find at h
    unfold Dir.AllP at ha
    cases hk : Nat.ble k x with
    | true => rw [hk] at h; exact Dir.find_all h ha.2
    | false => rw [hk] at h; exact Dir.find_all h ha.1

/-! ### Entry checks -/

/-- A value is present and is not 0. -/
def optNz (o : Option Nat) : Bool :=
  match o with
  | some x => nz x
  | none => false

/-- A value is present and is 0. -/
def optZero (o : Option Nat) : Bool :=
  match o with
  | some x => Nat.beq x 0
  | none => false

theorem optNz_iff {o : Option Nat} : optNz o = true ↔ ∃ x, o = some x ∧ x ≠ 0 := by
  cases o with
  | none => simp [optNz]
  | some x => simp [optNz, nz_true_iff]

theorem optZero_iff {o : Option Nat} : optZero o = true ↔ o = some 0 := by
  cases o with
  | none => simp [optZero]
  | some x => simp [optZero]

/-- The canonical key of the position after the side to move (Black if blk) plays q. -/
def childKey (b w : Nat) (blk : Bool) (q : Nat) : Nat :=
  bif blk then canonKey (b .|. bit q) w false else canonKey b (w .|. bit q) true

/-- The value of a child: the value in the terminal table if it is there, otherwise the value in the entry table. -/
def childVal (lk lf : Nat → Option Nat) (ck : Nat) : Option Nat :=
  match lf ck with
  | some x => some x
  | none => lk ck

/-- The board after playing q has at most 8 active points. -/
def childSmall (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif blk then small (b .|. bit q) w else small b (w .|. bit q)

/-- q is not a legal move, or in the position after it the opponent (the side to move there) wins. -/
def winsAt (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif legalAt b w blk q then optNz (childVal lk lf (childKey b w blk q)) else true

/-- q is not a legal move, or the position after it is in the table, or in the terminal table, or has at most 8 active points. -/
def coveredAt (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif legalAt b w blk q then
    bif (lk (childKey b w blk q)).isSome then true else
    bif (lf (childKey b w blk q)).isSome then true else childSmall b w blk q
  else true

/-- The check of the value v of the entry (b, w, blk).  r is the rank of this entry, lk / lf are the look-up functions of rank r + 1.
    v = 0     : in the position after every legal move the opponent wins (all children are in the table or the terminal table).
    v = m + 1 : m is a legal move and in the position after it the opponent loses.  And closure: the position after every legal
                move is in the table or is a terminal (for r >= 7 a child has 8 or more stones, so nothing is left to check). -/
def entryCheckM (r : Nat) (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (v : Nat) : Bool :=
  bif Nat.beq v 0 then allUpto (winsAt lk lf b w blk) 16
  else
    bif Nat.ble v 16 then
      bif legalAt b w blk (Nat.sub v 1) then
        bif optZero (childVal lk lf (childKey b w blk (Nat.sub v 1))) then
          bif Nat.ble 7 r then true else allUpto (coveredAt lk lf b w blk) 16
        else false
      else false
    else false

/-- The check of the entry with key k and value v. -/
def entryCheck (r : Nat) (lk lf : Nat → Option Nat) (k v : Nat) : Bool :=
  entryCheckM r lk lf (kb k) (kw k) (kblk k) v

/-- The check of the T6 terminal with key k and value x: T6 gives that value. -/
def leafCheck (k x : Nat) : Bool :=
  bif Nat.beq x 0 then t6MoverLoses (kb k) (kw k) (kblk k) else t6MoverWins (kb k) (kw k) (kblk k)

/-! ### Value function -/

/-- The value function on masks: true if the side to move (Black if blk) wins. -/
def evalMask (lk : Nat → Nat → Option Nat) (b w : Nat) (blk : Bool) : Bool :=
  bif small b w then !(t6MoverLoses b w blk)
  else optNz (lk (stones b w) (canonKey b w blk))

/-- The state of the point n of a board (a point with n >= 16 counts as vacant). -/
def cellAt (B : Board) (n : Nat) : Cell := if h : n < 16 then B ⟨n, h⟩ else Cell.empty

/-- The mask of the points among 0..n-1 whose state is c. -/
def maskOf (B : Board) (c : Cell) : Nat → Nat
  | 0 => 0
  | n+1 => bif decide (cellAt B n = c) then maskOf B c n .|. bit n else maskOf B c n

def isBlack : Color → Bool
  | .black => true
  | .white => false

/-- The value function on boards of the specification: true if c wins on the board B with c to move. -/
def evalBoardWith (lk : Nat → Nat → Option Nat) (B : Board) (c : Color) : Bool :=
  evalMask lk (maskOf B Cell.black 16) (maskOf B Cell.white 16) (isBlack c)

theorem col_isBlack (c : Color) : col (isBlack c) = c := by cases c <;> rfl

theorem isBlack_opp (c : Color) : isBlack c.opp = !isBlack c := by cases c <;> rfl

theorem testBit_maskOf (B : Board) (c : Cell) :
    ∀ n i, (maskOf B c n).testBit i = decide (i < n ∧ cellAt B i = c)
  | 0, i => by simp [maskOf]
  | n+1, i => by
    unfold maskOf
    by_cases hc : cellAt B n = c
    · simp only [hc, decide_true, cond_t, raw_or, Nat.testBit_or, testBit_maskOf B c n i, testBit_bit]
      by_cases hin : n = i
      · subst hin; simp [hc]
      · have : i < n + 1 ↔ i < n := by omega
        simp [hin, this]
    · simp only [hc, decide_false, cond_f, testBit_maskOf B c n i]
      by_cases hin : n = i
      · subst hin; simp [hc]
      · have : i < n + 1 ↔ i < n := by omega
        simp [this]

theorem maskOf_lt (B : Board) (c : Cell) : maskOf B c 16 < 65536 := by
  apply lt_65536_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp; omega

/-- Recovers the masks from the board built from them. -/
theorem maskOf_toBoard {b w : Nat} (h : OkM b w) :
    maskOf (toBoard b w) Cell.black 16 = b ∧ maskOf (toBoard b w) Cell.white 16 = w := by
  constructor
  · apply eq_of_testBit16 (maskOf_lt _ _) h.hb
    intro i hi
    rw [testBit_maskOf]
    have : cellAt (toBoard b w) i = toBoard b w ⟨i, hi⟩ := by simp [cellAt, hi]
    rw [this]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, hc⟩ => toBoard_black.1 hc, fun hb => ⟨hi, toBoard_black.2 hb⟩⟩
  · apply eq_of_testBit16 (maskOf_lt _ _) h.hw
    intro i hi
    rw [testBit_maskOf]
    have : cellAt (toBoard b w) i = toBoard b w ⟨i, hi⟩ := by simp [cellAt, hi]
    rw [this]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, hc⟩ => (toBoard_white h.disj).1 hc, fun hb => ⟨hi, (toBoard_white h.disj).2 hb⟩⟩

/-- Equal boards have equal masks. -/
theorem toBoard_inj {b w b' w' : Nat} (h : OkM b w) (h' : OkM b' w') (e : toBoard b w = toBoard b' w') :
    b = b' ∧ w = w' := by
  have h1 := maskOf_toBoard h
  have h2 := maskOf_toBoard h'
  rw [e] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem evalBoardWith_toBoard (lk : Nat → Nat → Option Nat) {b w : Nat} (h : OkM b w) (c : Color) :
    evalBoardWith lk (toBoard b w) c = evalMask lk b w (isBlack c) := by
  have h1 := (maskOf_toBoard h).1
  have h2 := (maskOf_toBoard h).2
  unfold evalBoardWith
  exact (congrArg (fun x => evalMask lk x (maskOf (toBoard b w) Cell.white 16) (isBlack c)) h1).trans
    (congrArg (fun y => evalMask lk b y (isBlack c)) h2)

theorem childKey_eq (b w : Nat) (blk : Bool) (q : Nat) :
    childKey b w blk q = canonKey (putM b w blk q).1 (putM b w blk q).2 (!blk) := by
  cases blk <;> simp only [childKey, putM, cond_t, cond_f, raw_or, Bool.not_true, Bool.not_false]

theorem childSmall_eq (b w : Nat) (blk : Bool) (q : Nat) :
    childSmall b w blk q = small (putM b w blk q).1 (putM b w blk q).2 := by
  cases blk <;> simp only [childSmall, putM, cond_t, cond_f, raw_or]

end NoGo4
