/-
NoGo4.Graph -- grid neighbours, reachability, correctness of the fill (grow), liberty test.

A relational model at the level of masks.  Points are natural numbers 0..15, sets of stones are masks, reachability is the inductive predicate Reach.
The link with the specification (NoGo4.Spec) is made in NoGo4.Bridge.
-/
import NoGo4.Bits
namespace NoGo4

theorem raw_and (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem raw_or (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem raw_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem raw_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem raw_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

theorem testBit_ffff (i : Nat) : (65535 : Nat).testBit i = decide (i < 16) := by
  have : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [this, Nat.testBit_two_pow_sub_one]

/-- Rewrites the bit of a constant into a computable form (used with c given explicitly). -/
theorem litBit (c i : Nat) : c.testBit i = decide (c / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

/-- The 4-neighbours of the grid (point numbers 0..15, row = p / 4). -/
def AdjN (p q : Nat) : Prop :=
  p < 16 ∧ q < 16 ∧ ((p / 4 = q / 4 ∧ (p + 1 = q ∨ q + 1 = p)) ∨ p + 4 = q ∨ q + 4 = p)

instance (p q : Nat) : Decidable (AdjN p q) := by unfold AdjN; infer_instance

theorem AdjN.symm {p q : Nat} (h : AdjN p q) : AdjN q p := by unfold AdjN at *; omega
theorem AdjN.lt_left {p q : Nat} (h : AdjN p q) : p < 16 := h.1
theorem AdjN.lt_right {p q : Nat} (h : AdjN p q) : q < 16 := h.2.1
theorem AdjN.ne {p q : Nat} (h : AdjN p q) : p ≠ q := by unfold AdjN at h; omega

/-! ### nbr -/

theorem testBit_nbr (x i : Nat) (hi : i < 16) :
    (nbr x).testBit i =
      ((decide (i % 4 ≠ 0) && x.testBit (i - 1)) || (decide (i % 4 ≠ 3) && x.testBit (i + 1))
        || (decide (4 ≤ i) && x.testBit (i - 4)) || x.testBit (i + 4)) := by
  unfold nbr
  simp only [raw_and, raw_or, raw_shl, raw_shr, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  rcases cases16 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [litBit 61166, litBit 30583, litBit 65535, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem nbr_lt {x : Nat} (hx : x < 65536) : nbr x < 65536 := by
  unfold nbr
  simp only [raw_and, raw_or, raw_shl, raw_shr]
  have h1 : (x &&& 0xEEEE) >>> 1 < 65536 := by
    have := Nat.shiftRight_le (x &&& 0xEEEE) 1
    have := @Nat.and_le_right x 0xEEEE
    omega
  have h2 : (x &&& 0x7777) <<< 1 < 65536 := by
    rw [Nat.shiftLeft_eq]
    have := @Nat.and_le_right x 0x7777
    omega
  have h3 : x >>> 4 < 65536 := by
    have := Nat.shiftRight_le x 4
    omega
  have h4 : (x <<< 4) &&& 0xFFFF < 65536 := and_lt_right _ (by decide)
  exact or_lt (or_lt h1 h2) (or_lt h3 h4)

theorem nbr_spec {x i : Nat} (hx : x < 65536) (hi : i < 16) :
    (nbr x).testBit i = true ↔ ∃ q, AdjN q i ∧ x.testBit q = true := by
  rw [testBit_nbr x i hi]
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h2
    · exact ⟨i - 1, by unfold AdjN; omega, h2⟩
    · have := lt16_of_testBit hx h2
      exact ⟨i + 1, by unfold AdjN; omega, h2⟩
    · exact ⟨i - 4, by unfold AdjN; omega, h2⟩
    · have := lt16_of_testBit hx h2
      exact ⟨i + 4, by unfold AdjN; omega, h2⟩
  · rintro ⟨q, hadj, hq⟩
    unfold AdjN at hadj
    have : (q = i - 1 ∧ i % 4 ≠ 0) ∨ (q = i + 1 ∧ i % 4 ≠ 3) ∨ (q = i - 4 ∧ 4 ≤ i) ∨ q = i + 4 := by omega
    rcases this with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;> simp [*]

theorem nbr_zero : nbr 0 = 0 := by decide

/-! ### Reachability -/

/-- Starting from p, one reaches q by stepping only on points of st (p itself need not belong to st). -/
inductive Reach (st : Nat) : Nat → Nat → Prop
  | refl (p : Nat) : Reach st p p
  | step {p q r : Nat} : Reach st p q → AdjN q r → st.testBit r = true → Reach st p r

theorem Reach.trans {st p q r : Nat} (h1 : Reach st p q) (h2 : Reach st q r) : Reach st p r := by
  induction h2 with
  | refl => exact h1
  | step _ hadj hr ih => exact Reach.step ih hadj hr

theorem Reach.head {st p q r : Nat} (hadj : AdjN p q) (hq : st.testBit q = true) (h : Reach st q r) :
    Reach st p r :=
  Reach.trans (Reach.step (Reach.refl p) hadj hq) h

theorem Reach.mem {st p q : Nat} (h : Reach st p q) (hp : st.testBit p = true) : st.testBit q = true := by
  induction h with
  | refl => exact hp
  | step _ _ hr _ => exact hr

theorem Reach.symm {st p q : Nat} (h : Reach st p q) (hp : st.testBit p = true) : Reach st q p := by
  induction h with
  | refl => exact Reach.refl _
  | step h1 hadj _ ih => exact Reach.head hadj.symm (h1.mem hp) ih

theorem Reach.mono {st st' p q : Nat} (hs : Sub st st') (h : Reach st p q) : Reach st' p q := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj hr ih => exact Reach.step ih hadj (hs _ hr)

theorem Reach.lt {st p q : Nat} (h : Reach st p q) (hp : p < 16) : q < 16 := by
  induction h with
  | refl => exact hp
  | step _ hadj _ _ => exact hadj.lt_right

/-! ### grow -/

/-- One step of the fill. -/
def growStep (st x : Nat) : Nat := x ||| (nbr x &&& st)

theorem grow_eq_iter : ∀ (f st x : Nat), grow f st x = iter (growStep st) f x
  | 0, _, _ => rfl
  | f+1, st, x => by
    unfold grow iter
    rw [grow_eq_iter f st]
    rfl

theorem growStep_infl (st x : Nat) : Sub x (growStep st x) := sub_or_left _ _

theorem growStep_lt (st : Nat) {x : Nat} (hx : x < 65536) : growStep st x < 65536 :=
  or_lt hx (and_lt_left _ (nbr_lt hx))

theorem growStep_zero (st : Nat) : growStep st 0 = 0 := by
  unfold growStep; rw [nbr_zero]; simp

theorem grow_lt {f st x : Nat} (hx : x < 65536) : grow f st x < 65536 := by
  rw [grow_eq_iter]
  exact iter_lt _ (fun _ h => growStep_lt st h) f x hx

theorem grow_sub (f st x : Nat) : Sub x (grow f st x) := by
  rw [grow_eq_iter]
  exact iter_sub _ (growStep_infl st) f x

/-- A point in the result of the fill is reached from the seed along st. -/
theorem grow_sound {f st x : Nat} (hx : x < 65536) {r : Nat} (h : (grow f st x).testBit r = true) :
    ∃ p, x.testBit p = true ∧ Reach st p r := by
  rw [grow_eq_iter] at h
  have key := iter_inv (growStep st)
    (fun y => y < 65536 ∧ ∀ r, y.testBit r = true → ∃ p, x.testBit p = true ∧ Reach st p r)
    (by
      intro y ⟨hy, hP⟩
      refine ⟨growStep_lt st hy, ?_⟩
      intro r hr
      unfold growStep at hr
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hr
      rcases hr with hr | ⟨hn, hs⟩
      · exact hP r hr
      · have hr16 := lt16_of_testBit (nbr_lt hy) hn
        obtain ⟨q, hadj, hq⟩ := (nbr_spec hy hr16).1 hn
        obtain ⟨p, hp, hreach⟩ := hP q hq
        exact ⟨p, hp, Reach.step hreach hadj hs⟩)
    f x ⟨hx, fun r hr => ⟨r, hr, Reach.refl r⟩⟩
  exact key.2 r h

/-- The fill with fuel 16 contains every point reached from the seed along st. -/
theorem grow_complete {st x : Nat} (hx : x < 65536) {p r : Nat} (hp : x.testBit p = true)
    (h : Reach st p r) : (grow 16 st x).testBit r = true := by
  have hfix : growStep st (grow 16 st x) = grow 16 st x := by
    rw [grow_eq_iter]
    exact iter_fix _ (growStep_infl st) (fun _ h => growStep_lt st h) (growStep_zero st) x hx
  have hg : grow 16 st x < 65536 := grow_lt hx
  induction h with
  | refl => exact grow_sub 16 st x _ hp
  | step _ hadj hr ih =>
    rw [← hfix]
    unfold growStep
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨(nbr_spec hg hadj.lt_right).2 ⟨_, hadj, ih⟩, hr⟩

/-! ### Liberties -/

/-- The group of the stone s of st has a liberty in e. -/
def HasLibM (st e s : Nat) : Prop := ∃ t x, Reach st s t ∧ AdjN t x ∧ e.testBit x = true

/-- Every stone of st belongs to a group with a liberty. -/
def AliveM (st e : Nat) : Prop := ∀ s, st.testBit s = true → HasLibM st e s

theorem alive_iff {st e : Nat} (hst : st < 65536) (he : e < 65536) : alive st e = true ↔ AliveM st e := by
  unfold alive
  simp only [raw_and]
  rw [beq_true_iff]
  have hseed : st &&& nbr e < 65536 := and_lt_left _ hst
  constructor
  · intro hg s hs
    rw [← hg] at hs
    obtain ⟨p, hp, hreach⟩ := grow_sound hseed hs
    simp only [Nat.testBit_and, Bool.and_eq_true] at hp
    obtain ⟨hpst, hpn⟩ := hp
    have hp16 := lt16_of_testBit hst hpst
    obtain ⟨x, hadj, hx⟩ := (nbr_spec he hp16).1 hpn
    exact ⟨p, x, hreach.symm hpst, hadj.symm, hx⟩
  · intro hal
    apply Sub.antisymm
    · intro r hr
      obtain ⟨p, hp, hreach⟩ := grow_sound hseed hr
      simp only [Nat.testBit_and, Bool.and_eq_true] at hp
      exact hreach.mem hp.1
    · intro s hs
      obtain ⟨t, x, hreach, hadj, hx⟩ := hal s hs
      have ht : st.testBit t = true := hreach.mem hs
      have htn : (nbr e).testBit t = true := (nbr_spec he hadj.lt_left).2 ⟨x, hadj.symm, hx⟩
      exact grow_complete hseed (by simp [ht, htn]) (hreach.symm hs)

end NoGo4
