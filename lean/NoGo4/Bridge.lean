/-
NoGo4.Bridge -- equivalence of the bitmask representation and the specification.

  toBoard b w               : the board of the specification represented by the pair of masks
  valid_iff                 : valid b w = true  ↔  Valid (toBoard b w)
  legalAt_iff               : legalAt b w blk p = true  ↔  Legal (toBoard b w) (col blk) p
  testBit_legalMask         : bit of legalMask = legalAt
-/
import NoGo4.Spec
import NoGo4.Graph
namespace NoGo4

/-- The board represented by the pair of masks (black b, white w). -/
def toBoard (b w : Nat) : Board :=
  fun p => bif b.testBit p.val then Cell.black else bif w.testBit p.val then Cell.white else Cell.empty

/-- blk = true means Black, false means White. -/
def col (blk : Bool) : Color := bif blk then Color.black else Color.white

/-- The pair of masks represents a board: the masks lie within 16 bits and are disjoint. -/
structure OkM (b w : Nat) : Prop where
  hb : b < 65536
  hw : w < 65536
  disj : b &&& w = 0

/-- The mask of the vacant points. -/
def emp (b w : Nat) : Nat := 0xFFFF ^^^ (b ||| w)

theorem disj_bit {b w : Nat} (h : b &&& w = 0) {i : Nat} (hb : b.testBit i = true) : w.testBit i = false := by
  have := congrArg (fun x => x.testBit i) h
  simp [hb] at this
  exact this

theorem testBit_emp {b w : Nat} (h : OkM b w) (i : Nat) :
    (emp b w).testBit i = (decide (i < 16) && !(b.testBit i || w.testBit i)) := by
  unfold emp
  rw [Nat.testBit_xor, testBit_ffff, Nat.testBit_or]
  by_cases hi : i < 16
  · simp [hi]
  · simp [hi, testBit_of_lt16 h.hb (Nat.le_of_not_lt hi), testBit_of_lt16 h.hw (Nat.le_of_not_lt hi)]

theorem emp_lt {b w : Nat} (h : OkM b w) : emp b w < 65536 :=
  xor_lt (by decide) (or_lt h.hb h.hw)

theorem emp_iff {b w : Nat} (h : OkM b w) {i : Nat} (hi : i < 16) :
    (emp b w).testBit i = true ↔ b.testBit i = false ∧ w.testBit i = false := by
  rw [testBit_emp h]
  cases b.testBit i <;> cases w.testBit i <;> simp [hi]

/-! ### Values of toBoard -/

theorem toBoard_black {b w : Nat} {p : Pt} : toBoard b w p = Cell.black ↔ b.testBit p.val = true := by
  unfold toBoard
  cases b.testBit p.val <;> cases w.testBit p.val <;> simp

theorem toBoard_white {b w : Nat} (hd : b &&& w = 0) {p : Pt} :
    toBoard b w p = Cell.white ↔ w.testBit p.val = true := by
  unfold toBoard
  cases hb : b.testBit p.val with
  | false => cases w.testBit p.val <;> simp
  | true => simp [disj_bit hd hb]

theorem toBoard_empty {b w : Nat} {p : Pt} :
    toBoard b w p = Cell.empty ↔ b.testBit p.val = false ∧ w.testBit p.val = false := by
  unfold toBoard
  cases b.testBit p.val <;> cases w.testBit p.val <;> simp

theorem adj_iff {p q : Pt} : Adj p q ↔ AdjN p.val q.val := by
  unfold Adj AdjN
  have := p.isLt
  have := q.isLt
  omega

/-! ### Conn and Reach -/

theorem conn_to_reach {B : Board} {st : Nat} {k : Cell} (hk : ∀ r : Pt, B r = k → st.testBit r.val = true)
    {p q : Pt} (hp : B p = k) (h : Conn B p q) : Reach st p.val q.val := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj hr ih => exact Reach.step ih (adj_iff.1 hadj) (hk _ (hr.trans hp))

theorem reach_to_conn {B : Board} {st : Nat} {k : Cell} (hk : ∀ r : Pt, st.testBit r.val = true → B r = k)
    {p : Pt} (hp : B p = k) {a n : Nat} (h : Reach st a n) (ha : a = p.val) :
    ∃ hn : n < 16, Conn B p ⟨n, hn⟩ := by
  induction h with
  | refl => subst ha; exact ⟨p.isLt, Conn.refl p⟩
  | step _ hadj hr ih =>
    obtain ⟨hq, hc⟩ := ih
    refine ⟨hadj.lt_right, Conn.step hc (adj_iff.2 hadj) ?_⟩
    rw [hk ⟨_, hadj.lt_right⟩ hr, hp]

/-! ### Validity -/

theorem valid_spec_iff {b w : Nat} (h : OkM b w) :
    Valid (toBoard b w) ↔ AliveM b (emp b w) ∧ AliveM w (emp b w) := by
  constructor
  · intro hv
    constructor
    · intro s hs
      have hs16 := lt16_of_testBit h.hb hs
      have hB : toBoard b w ⟨s, hs16⟩ = Cell.black := toBoard_black.2 hs
      obtain ⟨q, r, hc, hadj, hr⟩ := hv ⟨s, hs16⟩ (by rw [hB]; simp)
      exact ⟨q.val, r.val, conn_to_reach (k := Cell.black) (fun _ => toBoard_black.1) hB hc, adj_iff.1 hadj,
        (emp_iff h r.isLt).2 (toBoard_empty.1 hr)⟩
    · intro s hs
      have hs16 := lt16_of_testBit h.hw hs
      have hB : toBoard b w ⟨s, hs16⟩ = Cell.white := (toBoard_white h.disj).2 hs
      obtain ⟨q, r, hc, hadj, hr⟩ := hv ⟨s, hs16⟩ (by rw [hB]; simp)
      exact ⟨q.val, r.val, conn_to_reach (k := Cell.white) (fun _ => (toBoard_white h.disj).1) hB hc,
        adj_iff.1 hadj, (emp_iff h r.isLt).2 (toBoard_empty.1 hr)⟩
  · intro ⟨hab, haw⟩ p hp
    cases hbp : b.testBit p.val with
    | true =>
      have hB : toBoard b w p = Cell.black := toBoard_black.2 hbp
      obtain ⟨t, x, hreach, hadj, hx⟩ := hab p.val hbp
      obtain ⟨ht, hc⟩ := reach_to_conn (B := toBoard b w) (k := Cell.black) (fun _ => toBoard_black.2) hB hreach rfl
      exact ⟨⟨t, ht⟩, ⟨x, hadj.lt_right⟩, hc, adj_iff.2 hadj, toBoard_empty.2 ((emp_iff h hadj.lt_right).1 hx)⟩
    | false =>
      cases hwp : w.testBit p.val with
      | false => exact absurd (toBoard_empty.2 ⟨hbp, hwp⟩) hp
      | true =>
        have hB : toBoard b w p = Cell.white := (toBoard_white h.disj).2 hwp
        obtain ⟨t, x, hreach, hadj, hx⟩ := haw p.val hwp
        obtain ⟨ht, hc⟩ := reach_to_conn (B := toBoard b w) (k := Cell.white)
          (fun _ => (toBoard_white h.disj).2) hB hreach rfl
        exact ⟨⟨t, ht⟩, ⟨x, hadj.lt_right⟩, hc, adj_iff.2 hadj, toBoard_empty.2 ((emp_iff h hadj.lt_right).1 hx)⟩

theorem valid_eq (b w : Nat) : valid b w = (alive b (emp b w) && alive w (emp b w)) := by
  unfold valid emp
  simp only [raw_xor, raw_or]
  cases alive b (65535 ^^^ (b ||| w)) <;> rfl

/-- Validity at the level of masks: both colours have liberties. -/
theorem valid_iff_alive {b w : Nat} (h : OkM b w) :
    valid b w = true ↔ AliveM b (emp b w) ∧ AliveM w (emp b w) := by
  rw [valid_eq, Bool.and_eq_true, alive_iff h.hb (emp_lt h), alive_iff h.hw (emp_lt h)]

/-- The bitmask function valid agrees with Valid of the specification. -/
theorem valid_iff {b w : Nat} (h : OkM b w) : valid b w = true ↔ Valid (toBoard b w) := by
  rw [valid_iff_alive h, valid_spec_iff h]

/-! ### Moves -/

theorem nz_and_bit (x p : Nat) : nz (x &&& bit p) = x.testBit p := by
  rw [nz_eq]
  cases hx : x.testBit p with
  | true =>
    have : x &&& bit p ≠ 0 := by
      intro h0
      have := congrArg (fun y => y.testBit p) h0
      simp [hx, testBit_bit] at this
    simp [this]
  | false =>
    have : x &&& bit p = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, testBit_bit]
      by_cases hpi : p = i
      · subst hpi; simp [hx]
      · simp [hpi]
    simp [this]

theorem OkM.put_black {b w : Nat} (h : OkM b w) {p : Nat} (hp : p < 16) (hw : w.testBit p = false) :
    OkM (b ||| bit p) w := by
  refine ⟨or_lt h.hb (bit_lt hp), h.hw, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, testBit_bit]
  cases hb : b.testBit i with
  | true => simp [disj_bit h.disj hb]
  | false =>
    by_cases hpi : p = i
    · subst hpi; simp [hw]
    · simp [hpi]

theorem OkM.put_white {b w : Nat} (h : OkM b w) {p : Nat} (hp : p < 16) (hb : b.testBit p = false) :
    OkM b (w ||| bit p) := by
  refine ⟨h.hb, or_lt h.hw (bit_lt hp), ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, testBit_bit]
  cases hbi : b.testBit i with
  | false => simp
  | true =>
    have hne : p ≠ i := by intro e; subst e; rw [hb] at hbi; cases hbi
    simp [disj_bit h.disj hbi, hne]

theorem toBoard_put_black (b w : Nat) (p : Pt) :
    toBoard (b ||| bit p.val) w = place (toBoard b w) Color.black p := by
  funext q
  unfold toBoard place
  rw [Nat.testBit_or, testBit_bit]
  by_cases hq : q = p
  · subst hq; simp [Color.stone]
  · have : p.val ≠ q.val := fun e => hq (Fin.ext e.symm)
    simp [hq, this]

theorem toBoard_put_white {b w : Nat} {p : Pt} (hb : b.testBit p.val = false) :
    toBoard b (w ||| bit p.val) = place (toBoard b w) Color.white p := by
  funext q
  unfold toBoard place
  rw [Nat.testBit_or, testBit_bit]
  by_cases hq : q = p
  · subst hq; simp [Color.stone, hb]
  · have : p.val ≠ q.val := fun e => hq (Fin.ext e.symm)
    simp [hq, this]

/-- The pair of masks after a move. -/
def putM (b w : Nat) (blk : Bool) (p : Nat) : Nat × Nat :=
  bif blk then (b ||| bit p, w) else (b, w ||| bit p)

theorem legalAt_eq (b w : Nat) (blk : Bool) (p : Nat) :
    legalAt b w blk p =
      (!(b ||| w).testBit p && valid (putM b w blk p).1 (putM b w blk p).2) := by
  unfold legalAt putM
  simp only [raw_and, raw_or]
  rw [nz_and_bit]
  cases (b ||| w).testBit p <;> cases blk <;> rfl

theorem OkM.put {b w : Nat} (h : OkM b w) (blk : Bool) {p : Nat} (hp : p < 16)
    (he : (b ||| w).testBit p = false) : OkM (putM b w blk p).1 (putM b w blk p).2 := by
  rw [Nat.testBit_or] at he
  cases blk with
  | true => exact h.put_black hp (by cases hb : b.testBit p <;> simp_all)
  | false => exact h.put_white hp (by cases hb : b.testBit p <;> simp_all)

theorem toBoard_put {b w : Nat} (blk : Bool) {p : Pt} (he : (b ||| w).testBit p.val = false) :
    toBoard (putM b w blk p.val).1 (putM b w blk p.val).2 = place (toBoard b w) (col blk) p := by
  rw [Nat.testBit_or] at he
  cases blk with
  | true => exact toBoard_put_black b w p
  | false =>
    have hb : b.testBit p.val = false := by cases hb : b.testBit p.val <;> simp_all
    exact toBoard_put_white (w := w) hb

/-- The bitmask function legalAt agrees with Legal of the specification. -/
theorem legalAt_iff {b w : Nat} (h : OkM b w) (blk : Bool) (p : Pt) :
    legalAt b w blk p.val = true ↔ Legal (toBoard b w) (col blk) p := by
  rw [legalAt_eq]
  unfold Legal
  cases he : (b ||| w).testBit p.val with
  | true =>
    have : toBoard b w p ≠ Cell.empty := by
      intro hemp
      have := toBoard_empty.1 hemp
      rw [Nat.testBit_or, this.1, this.2] at he
      cases he
    simp [this]
  | false =>
    have hemp : toBoard b w p = Cell.empty := by
      rw [Nat.testBit_or] at he
      apply toBoard_empty.2
      cases hb : b.testBit p.val <;> cases hw : w.testBit p.val <;> simp_all
    rw [← toBoard_put blk he, ← valid_iff (h.put blk p.isLt he)]
    simp [hemp]

/-- The bits of legalMask are legalAt. -/
theorem testBit_legalMask (b w : Nat) (blk : Bool) :
    ∀ k i, (legalMask b w blk k).testBit i = (decide (i < k) && legalAt b w blk i)
  | 0, i => by simp [legalMask]
  | k+1, i => by
    unfold legalMask
    have ih := testBit_legalMask b w blk k i
    cases hk : legalAt b w blk k with
    | true =>
      simp only [Bool.cond_true, raw_or, Nat.testBit_or, ih, testBit_bit]
      by_cases hik : k = i
      · subst hik; simp [hk]
      · by_cases hlt : i < k
        · simp [hik, hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ i < k + 1 := by omega
          simp [hik, hlt, this]
    | false =>
      simp only [Bool.cond_false, ih]
      by_cases hik : k = i
      · subst hik; simp [hk]
      · by_cases hlt : i < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have : ¬ i < k + 1 := by omega
          simp [hlt, this]

theorem legalMask_lt (b w : Nat) (blk : Bool) : legalMask b w blk 16 < 65536 := by
  apply lt_65536_of_testBit
  intro i hi
  rw [testBit_legalMask]
  have : ¬ i < 16 := by omega
  simp [this]

/-- If okBoard is true, the pair of masks represents a valid board. -/
theorem okBoard_iff {b w : Nat} : okBoard b w = true ↔ OkM b w ∧ valid b w = true := by
  unfold okBoard
  simp only [raw_and]
  rw [ble_eq_decide, ble_eq_decide, beq_eq_decide]
  constructor
  · intro h
    by_cases h1 : b ≤ 65535
    · by_cases h2 : w ≤ 65535
      · by_cases h3 : b &&& w = 0
        · simp [h1, h2, h3] at h
          exact ⟨⟨by omega, by omega, h3⟩, h⟩
        · simp [h1, h2, h3] at h
      · simp [h1, h2] at h
    · simp [h1] at h
  · intro ⟨hok, hv⟩
    have h1 : b ≤ 65535 := by have := hok.hb; omega
    have h2 : w ≤ 65535 := by have := hok.hw; omega
    simp [h1, h2, hok.disj, hv]

/-- The bits of legalMask agree with the legal moves of the specification. -/
theorem legalMask_iff {b w : Nat} (h : OkM b w) (blk : Bool) (p : Pt) :
    (legalMask b w blk 16).testBit p.val = true ↔ Legal (toBoard b w) (col blk) p := by
  rw [testBit_legalMask, Bool.and_eq_true, decide_eq_true_eq, legalAt_iff h blk p]
  exact ⟨fun h => h.2, fun h => ⟨p.isLt, h⟩⟩

end NoGo4
