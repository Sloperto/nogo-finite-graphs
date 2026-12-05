/-
NoGo4.Loops -- shared lemmas for the soundness proof of T6.

  * rewrite rules turning primitive Nat operations into notation (not of rfl form, so simp builds proof terms)
  * the meaning of orUpto / andUpto / allUpto
  * invariants and fixed points of itn (r-fold iteration)
  * cnt, sel (numbering of the active points)
  * arithmetic for setting one bit of a number (2^k + j)
-/
import NoGo4.T6
import NoGo4.Graph
namespace NoGo4

/-! ### Rewrite rules -/

theorem rw_and (a b : Nat) : Nat.land a b = a &&& b := Eq.trans rfl rfl
theorem rw_or (a b : Nat) : Nat.lor a b = a ||| b := Eq.trans rfl rfl
theorem rw_xor (a b : Nat) : Nat.xor a b = a ^^^ b := Eq.trans rfl rfl
theorem rw_shl (a b : Nat) : Nat.shiftLeft a b = a <<< b := Eq.trans rfl rfl
theorem rw_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := Eq.trans rfl rfl
theorem rw_add (a b : Nat) : Nat.add a b = a + b := Eq.trans rfl rfl
theorem rw_sub (a b : Nat) : Nat.sub a b = a - b := Eq.trans rfl rfl
theorem rw_pow (a b : Nat) : Nat.pow a b = a ^ b := Eq.trans rfl rfl

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem cond_and_iff {c x : Bool} : (bif c then x else false) = true ↔ c = true ∧ x = true := by
  cases c <;> cases x <;> simp

theorem and_eq_zero_of {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = false) : x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hx : x.testBit i with
  | false => rfl
  | true => rw [h i hx]; rfl

theorem nz_iff_testBit {x : Nat} : nz x = true ↔ ∃ s, x.testBit s = true := by
  rw [nz_true_iff]
  constructor
  · intro h; exact Nat.exists_testBit_of_ne_zero h
  · intro ⟨s, hs⟩ hz
    rw [hz, Nat.zero_testBit] at hs
    cases hs

theorem nz_and_iff {x y : Nat} : nz (x &&& y) = true ↔ ∃ s, x.testBit s = true ∧ y.testBit s = true := by
  rw [nz_iff_testBit]
  constructor
  · intro ⟨s, hs⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at hs
    exact ⟨s, hs⟩
  · intro ⟨s, hs⟩
    exact ⟨s, by rw [Nat.testBit_and, Bool.and_eq_true]; exact hs⟩

/-- The complement within 16 bits. -/
theorem compl16_iff {A s : Nat} (hA : A < 65536) :
    (65535 ^^^ A).testBit s = true ↔ s < 16 ∧ A.testBit s = false := by
  rw [Nat.testBit_xor, testBit_ffff]
  by_cases hs : s < 16
  · cases h : A.testBit s <;> simp [hs]
  · rw [testBit_of_lt16 hA (by omega)]; simp [hs]

theorem testBit_cond_zero (c : Bool) (x p : Nat) :
    (bif c then x else 0).testBit p = true ↔ c = true ∧ x.testBit p = true := by
  cases c <;> simp

theorem testBit_cond_bit (c : Bool) (v p : Nat) :
    (bif c then bit v else 0).testBit p = true ↔ c = true ∧ v = p := by
  cases c <;> simp [testBit_bit]

/-! ### orUpto / andUpto / allUpto -/

theorem testBit_orUpto (f : Nat → Nat) (j : Nat) :
    ∀ k, (orUpto f k).testBit j = true ↔ ∃ i, i < k ∧ (f i).testBit j = true
  | 0 => by
    unfold orUpto
    simp
  | k+1 => by
    unfold orUpto
    rw [rw_or, Nat.testBit_or, Bool.or_eq_true, testBit_orUpto f j k]
    constructor
    · intro h
      rcases h with ⟨i, hi, h⟩ | h
      · exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · intro ⟨i, hi, h⟩
      by_cases hik : i = k
      · subst hik; exact Or.inr h
      · exact Or.inl ⟨i, by omega, h⟩

theorem testBit_andUpto (U : Nat) (f : Nat → Nat) (j : Nat) :
    ∀ k, (andUpto U f k).testBit j = true ↔ U.testBit j = true ∧ ∀ i, i < k → (f i).testBit j = true
  | 0 => by
    unfold andUpto
    simp
  | k+1 => by
    unfold andUpto
    rw [rw_and, Nat.testBit_and, Bool.and_eq_true, testBit_andUpto U f j k]
    constructor
    · intro ⟨⟨hU, h⟩, hk⟩
      refine ⟨hU, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; exact hk
      · exact h i (by omega)
    · intro ⟨hU, h⟩
      exact ⟨⟨hU, fun i hi => h i (by omega)⟩, h k (by omega)⟩

theorem allUpto_iff (g : Nat → Bool) : ∀ k, allUpto g k = true ↔ ∀ i, i < k → g i = true
  | 0 => by
    unfold allUpto
    simp
  | k+1 => by
    unfold allUpto
    cases hk : g k with
    | false =>
      simp only [cond_f]
      constructor
      · intro h; cases h
      · intro h; have := h k (by omega); rw [hk] at this; cases this
    | true =>
      simp only [cond_t]
      rw [allUpto_iff g k]
      constructor
      · intro h i hi
        by_cases hik : i = k
        · subst hik; exact hk
        · exact h i (by omega)
      · intro h i hi; exact h i (by omega)

theorem allUpto_false_iff (g : Nat → Bool) : ∀ k, allUpto g k = false ↔ ∃ i, i < k ∧ g i = false
  | 0 => by
    unfold allUpto
    simp
  | k+1 => by
    unfold allUpto
    cases hk : g k with
    | false =>
      simp only [cond_f]
      exact ⟨fun _ => ⟨k, by omega, hk⟩, fun _ => trivial⟩
    | true =>
      simp only [cond_t]
      rw [allUpto_false_iff g k]
      constructor
      · intro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
      · intro ⟨i, hi, h⟩
        by_cases hik : i = k
        · subst hik; rw [hk] at h; cases h
        · exact ⟨i, by omega, h⟩

/-! ### itn -/

theorem itn_zero (F : Nat → Nat) (x : Nat) : itn F 0 x = x := rfl
theorem itn_succ (F : Nat → Nat) (r x : Nat) : itn F (r+1) x = itn F r (F x) := rfl

theorem itn_succ' (F : Nat → Nat) : ∀ r x, itn F (r+1) x = F (itn F r x)
  | 0, x => by rw [itn_succ, itn_zero, itn_zero]
  | r+1, x => by
    have h1 : itn F (r+1+1) x = itn F (r+1) (F x) := itn_succ F (r+1) x
    have h2 : itn F (r+1) (F x) = F (itn F r (F x)) := itn_succ' F r (F x)
    have h3 : itn F (r+1) x = itn F r (F x) := itn_succ F r x
    rw [h1, h2, h3]

theorem itn_inv (F : Nat → Nat) (P : Nat → Prop) (hP : ∀ x, P x → P (F x)) : ∀ r x, P x → P (itn F r x)
  | 0, x, h => by rw [itn_zero]; exact h
  | r+1, x, h => by rw [itn_succ]; exact itn_inv F P hP r (F x) (hP x h)

theorem itn_sub (F : Nat → Nat) (hinfl : ∀ x, Sub x (F x)) : ∀ r x, Sub x (itn F r x)
  | 0, x => by rw [itn_zero]; exact Sub.refl x
  | r+1, x => by rw [itn_succ]; exact (hinfl x).trans (itn_sub F hinfl r (F x))

theorem itn_of_fix (F : Nat → Nat) {x : Nat} (h : F x = x) : ∀ r, itn F r x = x
  | 0 => itn_zero F x
  | r+1 => by rw [itn_succ, h]; exact itn_of_fix F h r

theorem itn_fix_aux (F : Nat → Nat) (C : Nat) (hC : C < 65536) (hinfl : ∀ x, Sub x (F x))
    (hbd : ∀ x, Sub x C → Sub (F x) C) :
    ∀ r x, Sub x C → cnt C 16 ≤ cnt x 16 + r → F (itn F r x) = itn F r x
  | 0, x, hx, h => by
    rw [itn_zero]
    have hxC : x = C := by
      apply Decidable.by_contra
      intro hne
      have := cnt_lt_of_ne hx hC hne
      omega
    rw [hxC]
    exact Sub.antisymm (hbd C (Sub.refl C)) (hinfl C)
  | r+1, x, hx, h => by
    rw [itn_succ]
    by_cases hfx : F x = x
    · rw [hfx, itn_of_fix F hfx r]; exact hfx
    · have hlt := cnt_lt_of_ne (hinfl x) ((hbd x hx).lt hC) (Ne.symm hfx)
      exact itn_fix_aux F C hC hinfl hbd r (F x) (hbd x hx) (by omega)

/-- An F that only grows inside C reaches a fixed point within 7 rounds if C has at most 8 elements. -/
theorem itn_fix7 (F : Nat → Nat) (C : Nat) (hC : C < 65536) (hinfl : ∀ x, Sub x (F x))
    (hbd : ∀ x, Sub x C → Sub (F x) C) (h0 : F 0 = 0) (hcnt : cnt C 16 ≤ 8)
    {x : Nat} (hx : Sub x C) : F (itn F 7 x) = itn F 7 x := by
  by_cases hz : x = 0
  · rw [hz, itn_of_fix F h0 7]; exact h0
  · obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hz
    have hj16 := lt16_of_testBit (hx.lt hC) hj
    have := cnt_pos hj 16 hj16
    exact itn_fix_aux F C hC hinfl hbd 7 x hx (by omega)

/-! ### cnt, sel -/

theorem cnt_zero (x : Nat) : cnt x 0 = 0 := rfl
theorem cnt_succ (x k : Nat) : cnt x (k+1) = bif tb x k then Nat.succ (cnt x k) else cnt x k := rfl

theorem cnt_or_bit {x p : Nat} (hp : x.testBit p = false) :
    ∀ k, cnt (x ||| bit p) k = cnt x k + (if p < k then 1 else 0)
  | 0 => by simp [cnt_zero]
  | k+1 => by
    rw [cnt_succ, cnt_succ, tb_eq, tb_eq, Nat.testBit_or, testBit_bit, cnt_or_bit hp k]
    by_cases hpk : p = k
    · subst hpk
      simp [hp]
    · by_cases hlt : p < k
      · have hlt' : p < k + 1 := by omega
        cases hx : x.testBit k <;> simp [hpk, hlt, hlt'] <;> omega
      · have hlt' : ¬ p < k + 1 := by omega
        cases hx : x.testBit k <;> simp [hpk, hlt, hlt'] <;> omega

theorem sel_zero (A i : Nat) : sel A 0 i = 0 := rfl
theorem sel_succ (A k i : Nat) :
    sel A (k+1) i = bif tb A k then (bif Nat.beq i (cnt A k) then k else sel A k i) else sel A k i := rfl

/-- The i-th active point is an active point, and exactly i active points precede it. -/
theorem sel_spec (A : Nat) :
    ∀ k i, i < cnt A k → sel A k i < k ∧ A.testBit (sel A k i) = true ∧ cnt A (sel A k i) = i
  | 0, i, h => by rw [cnt_zero] at h; omega
  | k+1, i, h => by
    rw [cnt_succ] at h
    rw [sel_succ]
    cases hk : tb A k with
    | false =>
      rw [hk] at h
      simp only [cond_f] at h ⊢
      obtain ⟨h1, h2, h3⟩ := sel_spec A k i h
      exact ⟨by omega, h2, h3⟩
    | true =>
      rw [hk] at h
      simp only [cond_t] at h ⊢
      by_cases hi : i = cnt A k
      · rw [beq_true_iff.2 hi]
        simp only [cond_t]
        exact ⟨by omega, by rw [← tb_eq]; exact hk, hi.symm⟩
      · rw [beq_false_iff.2 hi]
        simp only [cond_f]
        obtain ⟨h1, h2, h3⟩ := sel_spec A k i (by omega)
        exact ⟨by omega, h2, h3⟩

/-- The active point p is the active point with index (number of active points before it). -/
theorem sel_of_mem (A : Nat) :
    ∀ k p, p < k → A.testBit p = true → cnt A p < cnt A k ∧ sel A k (cnt A p) = p
  | 0, p, h, _ => by omega
  | k+1, p, hp, hA => by
    rw [cnt_succ, sel_succ]
    by_cases hpk : p = k
    · subst hpk
      have ht : tb A p = true := by rw [tb_eq]; exact hA
      rw [ht]
      simp only [cond_t]
      rw [beq_true_iff.2 rfl]
      simp only [cond_t]
      exact ⟨by omega, trivial⟩
    · obtain ⟨h1, h2⟩ := sel_of_mem A k p (by omega) hA
      cases hk : tb A k with
      | false => simp only [cond_f]; exact ⟨h1, h2⟩
      | true =>
        simp only [cond_t]
        have hne : cnt A p ≠ cnt A k := by omega
        rw [beq_false_iff.2 hne]
        simp only [cond_f]
        exact ⟨by omega, h2⟩

/-! ### Setting one bit of a number -/

theorem testBit_pow_add_hi {j k i : Nat} (h : j.testBit k = false) (hi : k < i) :
    (2 ^ k + j).testBit i = j.testBit i := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + (k+1) := ⟨i - (k+1), by omega⟩
  rw [Nat.testBit_add, Nat.testBit_add]
  have hq : (2 ^ k + j) / 2 ^ (k+1) = j / 2 ^ (k+1) := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : j / 2 ^ k % 2 = 0 := by
      have h2 := h
      rw [Nat.testBit_eq_decide_div_mod_eq] at h2
      simp at h2
      omega
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_div_right _ hpos]
    omega
  rw [hq]

/-- If bit k of the number j is 0, then 2^k + j is j with that bit set. -/
theorem testBit_pow_add {j k : Nat} (h : j.testBit k = false) (i : Nat) :
    (2 ^ k + j).testBit i = (decide (i = k) || j.testBit i) := by
  rcases Nat.lt_trichotomy i k with hlt | heq | hgt
  · rw [Nat.testBit_two_pow_add_gt hlt]
    have : ¬ i = k := by omega
    simp [this]
  · subst heq
    rw [Nat.testBit_two_pow_add_eq, h]
    simp
  · rw [testBit_pow_add_hi h hgt]
    have : ¬ i = k := by omega
    simp [this]

end NoGo4
