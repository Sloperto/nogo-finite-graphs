/-
NoGo4.Bits -- basic properties of the bitmask functions.

Transfers tb to Nat.testBit and collects the lemmas needed to treat 16-bit masks as sets of points.
-/
import NoGo4.Basic
namespace NoGo4

/-! ### cond: rewrite rules that are not definitional equalities

Bool.cond_true / Bool.cond_false are rfl lemmas, so simp rewrites with them without a proof term (by definitional
equality).  The kernel is then left with checks such as `cond false a (Nat.lor A B) =?= A ||| B`, and there it first
unfolds Nat.lor (Nat.bitwise), which has a large height, in order to compute A (measured: 5 s and 1 GB for one theorem).
The two rules below are not of rfl form, so simp builds a congruence proof term and the kernel check is a syntactic comparison. -/

theorem cond_t {α : Type} (a b : α) : (bif true then a else b) = a := Eq.trans rfl rfl

theorem cond_f {α : Type} (a b : α) : (bif false then a else b) = b := Eq.trans rfl rfl

/-! ### Nat.beq / Nat.ble / tb / nz -/

theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false => simp [Nat.ne_of_beq_eq_false h]

theorem beq_true_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by
  rw [beq_eq_decide]; simp

theorem beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [beq_eq_decide]; simp

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => simp [Nat.le_of_ble_eq_true h]
  | false =>
    have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    simp [this]

theorem tb_eq (x i : Nat) : tb x i = x.testBit i := by
  unfold tb
  rw [beq_eq_decide, Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.shiftRight_eq_div_pow]

theorem nz_eq (x : Nat) : nz x = decide (x ≠ 0) := by
  unfold nz; rw [ble_eq_decide]
  cases x <;> simp

theorem nz_true_iff {x : Nat} : nz x = true ↔ x ≠ 0 := by rw [nz_eq]; simp

theorem bit_eq (p : Nat) : bit p = 2 ^ p := by
  unfold bit; simp [Nat.one_shiftLeft]

theorem testBit_bit (p i : Nat) : (bit p).testBit i = decide (p = i) := by
  rw [bit_eq, Nat.testBit_two_pow]

/-! ### 16-bit masks -/

theorem testBit_of_lt16 {x i : Nat} (hx : x < 65536) (hi : 16 ≤ i) : x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have : (2:Nat) ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have h16 : (2:Nat) ^ 16 = 65536 := by decide
  omega

theorem lt16_of_testBit {x i : Nat} (hx : x < 65536) (h : x.testBit i = true) : i < 16 := by
  apply Decidable.by_contra
  intro hn
  rw [testBit_of_lt16 hx (by omega)] at h
  cases h

theorem lt_65536_of_testBit {x : Nat} (h : ∀ i, 16 ≤ i → x.testBit i = false) : x < 65536 := by
  have := Nat.lt_pow_two_of_testBit (n := 16) x h
  have h16 : (2:Nat) ^ 16 = 65536 := by decide
  omega

theorem eq_of_testBit16 {x y : Nat} (hx : x < 65536) (hy : y < 65536)
    (h : ∀ i, i < 16 → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · exact h i hi
  · rw [testBit_of_lt16 hx (by omega), testBit_of_lt16 hy (by omega)]

theorem bit_lt {p : Nat} (hp : p < 16) : bit p < 65536 := by
  apply lt_65536_of_testBit
  intro i hi
  rw [testBit_bit]; simp; omega

theorem or_lt {x y : Nat} (hx : x < 65536) (hy : y < 65536) : x ||| y < 65536 := by
  have := Nat.or_lt_two_pow (n := 16) (by simpa using hx) (by simpa using hy)
  simpa using this

theorem and_lt_left {x : Nat} (y : Nat) (hx : x < 65536) : x &&& y < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

theorem and_lt_right (x : Nat) {y : Nat} (hy : y < 65536) : x &&& y < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_right hy

theorem xor_lt {x y : Nat} (hx : x < 65536) (hy : y < 65536) : x ^^^ y < 65536 := by
  have := Nat.xor_lt_two_pow (n := 16) (by simpa using hx) (by simpa using hy)
  simpa using this

/-- The subset relation (bitwise). -/
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true

theorem Sub.refl (x : Nat) : Sub x x := fun _ h => h

theorem Sub.trans {x y z : Nat} (h1 : Sub x y) (h2 : Sub y z) : Sub x z := fun i h => h2 i (h1 i h)

theorem sub_or_left (x y : Nat) : Sub x (x ||| y) := fun i h => by simp [h]

theorem sub_or_right (x y : Nat) : Sub y (x ||| y) := fun i h => by simp [h]

theorem Sub.lt {x y : Nat} (h : Sub x y) (hy : y < 65536) : x < 65536 := by
  apply lt_65536_of_testBit
  intro i hi
  cases hx : x.testBit i with
  | false => rfl
  | true => have := h i hx; rw [testBit_of_lt16 hy hi] at this; cases this

theorem Sub.antisymm {x y : Nat} (h1 : Sub x y) (h2 : Sub y x) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hx : x.testBit i with
  | true => exact (h1 i hx).symm
  | false =>
    cases hy : y.testBit i with
    | false => rfl
    | true => have := h2 i hy; rw [hx] at this; cases this

/-! ### Case split into 16 cases -/

theorem cases16 {i : Nat} (hi : i < 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

/-! ### cnt: number of elements -/

theorem cnt_le (x : Nat) : ∀ k, cnt x k ≤ k
  | 0 => Nat.le_refl 0
  | k+1 => by
    have := cnt_le x k
    unfold cnt; cases tb x k <;> simp <;> omega

theorem cnt_mono {x y : Nat} (h : Sub x y) : ∀ k, cnt x k ≤ cnt y k
  | 0 => Nat.le_refl 0
  | k+1 => by
    have ih := cnt_mono h k
    unfold cnt
    cases hx : tb x k with
    | false => cases tb y k <;> simp <;> omega
    | true =>
      have : tb y k = true := by rw [tb_eq] at hx ⊢; exact h k hx
      simp [this]; omega

theorem cnt_lt {x y : Nat} (h : Sub x y) {j : Nat} (hxj : x.testBit j = false) (hyj : y.testBit j = true) :
    ∀ k, j < k → cnt x k < cnt y k
  | 0, hk => absurd hk (Nat.not_lt_zero j)
  | k+1, hk => by
    unfold cnt
    by_cases hjk : j = k
    · subst hjk
      have ih := cnt_mono h j
      simp [tb_eq, hxj, hyj]; omega
    · have ih := cnt_lt h hxj hyj k (by omega)
      cases hx : tb x k with
      | false => cases tb y k <;> simp <;> omega
      | true =>
        have : tb y k = true := by rw [tb_eq] at hx ⊢; exact h k hx
        simp [this]; omega

theorem cnt_pos {x : Nat} {j : Nat} (h : x.testBit j = true) : ∀ k, j < k → 0 < cnt x k
  | 0, hk => absurd hk (Nat.not_lt_zero j)
  | k+1, hk => by
    unfold cnt
    by_cases hjk : j = k
    · subst hjk; simp [tb_eq, h]
    · have ih := cnt_pos h k (by omega)
      cases tb x k <;> simp <;> omega

/-- Along a proper inclusion the number of elements grows. -/
theorem cnt_lt_of_ne {x y : Nat} (h : Sub x y) (hy : y < 65536) (hne : x ≠ y) : cnt x 16 < cnt y 16 := by
  have hx : x < 65536 := h.lt hy
  have : ∃ j, j < 16 ∧ x.testBit j = false ∧ y.testBit j = true := by
    apply Decidable.by_contra
    intro hno
    apply hne
    apply eq_of_testBit16 hx hy
    intro i hi
    cases hxi : x.testBit i with
    | true => exact (h i hxi).symm
    | false =>
      cases hyi : y.testBit i with
      | false => rfl
      | true => exact absurd ⟨i, hi, hxi, hyi⟩ hno
  obtain ⟨j, hj, hxj, hyj⟩ := this
  exact cnt_lt h hxj hyj 16 hj

/-! ### Iteration to a fixed point -/

/-- Iterates F until a fixed point appears (within the fuel limit). -/
def iter (F : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | f+1, x => bif Nat.beq (F x) x then x else iter F f (F x)

theorem iter_fix_aux (F : Nat → Nat) (hinfl : ∀ x, Sub x (F x)) (hbd : ∀ x, x < 65536 → F x < 65536) :
    ∀ f x, x < 65536 → 16 < cnt x 16 + f → F (iter F f x) = iter F f x
  | 0, x, _, h => by have := cnt_le x 16; omega
  | f+1, x, hx, h => by
    unfold iter
    by_cases hfx : F x = x
    · simp [hfx]
    · have hlt := cnt_lt_of_ne (hinfl x) (hbd x hx) (Ne.symm hfx)
      have ih := iter_fix_aux F hinfl hbd f (F x) (hbd x hx) (by omega)
      simp [beq_eq_decide, hfx, ih]

/-- Fuel 16 reaches a fixed point. -/
theorem iter_fix (F : Nat → Nat) (hinfl : ∀ x, Sub x (F x)) (hbd : ∀ x, x < 65536 → F x < 65536)
    (h0 : F 0 = 0) (x : Nat) (hx : x < 65536) : F (iter F 16 x) = iter F 16 x := by
  by_cases hz : x = 0
  · subst hz; unfold iter; simp [h0]
  · have : ∃ j, x.testBit j = true := Nat.exists_testBit_of_ne_zero hz
    obtain ⟨j, hj⟩ := this
    have hj16 := lt16_of_testBit hx hj
    have := cnt_pos hj 16 hj16
    exact iter_fix_aux F hinfl hbd 16 x hx (by omega)

theorem iter_sub (F : Nat → Nat) (hinfl : ∀ x, Sub x (F x)) : ∀ f x, Sub x (iter F f x)
  | 0, x => Sub.refl x
  | f+1, x => by
    unfold iter
    cases Nat.beq (F x) x with
    | true => exact Sub.refl x
    | false => exact (hinfl x).trans (iter_sub F hinfl f (F x))

theorem iter_lt (F : Nat → Nat) (hbd : ∀ x, x < 65536 → F x < 65536) : ∀ f x, x < 65536 → iter F f x < 65536
  | 0, _, hx => hx
  | f+1, x, hx => by
    unfold iter
    cases Nat.beq (F x) x with
    | true => exact hx
    | false => exact iter_lt F hbd f (F x) (hbd x hx)

/-- Invariant of the iteration: if P holds at x and F preserves P, then P holds at the result. -/
theorem iter_inv (F : Nat → Nat) (P : Nat → Prop) (hP : ∀ x, P x → P (F x)) : ∀ f x, P x → P (iter F f x)
  | 0, _, hx => hx
  | f+1, x, hx => by
    unfold iter
    cases Nat.beq (F x) x with
    | true => exact hx
    | false => exact iter_inv F P hP f (F x) (hP x hx)

end NoGo4
