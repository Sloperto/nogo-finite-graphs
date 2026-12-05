/-
NoGo4.T6Bits -- bit-parallel T6 = scalar T6 (step 2 of T6).

For a pattern number j (16 bits: low 8 bits = C_black, high 8 bits = C_white, vertex v = the active point sel A 16 v) it shows
  * bit j of validP = validS (extM A 0 j n) (extM A 8 j n)
  * bit j of loseAt = loseS ... (extM A 0 j n) (extM A 8 j n)        (when j is an element of R)
and concludes that the two evaluators give the same value at the root (j = 0):

  t6MoverLoses_eq : t6MoverLoses b w blk = t6MoverLosesS b w blk
  t6MoverWins_eq  : t6MoverWins b w blk  = t6MoverWinsS b w blk

The propagation of the bit-parallel version has 7 rounds (as in the scalar version), so the two versions agree on
all disjoint patterns, with no bound on the number of stones (such as at most 4 per colour).
The proofs are for arbitrary (U, km) (BitCtx); U16 and Km are substituted only at the end.
-/
import NoGo4.T6Game
namespace NoGo4

theorem cond_false_eq_and (x y : Bool) : (bif x then y else false) = (x && y) := by
  cases x <;> rfl

theorem not_eq_of_iff {x y : Bool} (h : x = true ↔ y = false) : (!x) = y := by
  cases x <;> cases y <;> simp_all

/-! ### Constants: U16, Km -/

theorem testBit_allBelow (m j : Nat) : (allBelow m).testBit j = decide (j < 2 ^ m) := by
  unfold allBelow
  simp only [rw_sub, rw_pow]
  exact Nat.testBit_two_pow_sub_one (2 ^ m) j

theorem kmB_zero (k : Nat) : kmB k 0 = 0 := rfl
theorem kmB_succ (k m : Nat) :
    kmB k (m+1) = bif Nat.beq m k then allBelow m .<<. Nat.pow 2 m
                  else kmB k m .|. (kmB k m .<<. Nat.pow 2 m) := rfl

theorem testBit_kmB (k : Nat) : ∀ m j, (kmB k m).testBit j = (decide (j < 2 ^ m) && j.testBit k)
  | 0, j => by
    rw [kmB_zero, Nat.zero_testBit]
    apply bool_ext
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h; cases h
    · intro ⟨h1, h2⟩
      have h0 : j = 0 := by
        have : (2:Nat) ^ 0 = 1 := rfl
        omega
      rw [h0, Nat.zero_testBit] at h2
      exact h2
  | m+1, j => by
    rw [kmB_succ]
    have hpow : (2:Nat) ^ (m+1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hmk : m = k
    · rw [beq_true_iff.2 hmk, cond_t, rw_shl, rw_pow, Nat.testBit_shiftLeft, testBit_allBelow, ← hmk]
      apply bool_ext
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        obtain ⟨j0, rfl⟩ : ∃ j0, j = 2 ^ m + j0 := ⟨j - 2 ^ m, by omega⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
        rfl
      · intro ⟨h1, h2⟩
        have := Nat.ge_two_pow_of_testBit h2
        exact ⟨this, by omega⟩
    · rw [beq_false_iff.2 hmk, cond_f, rw_or, rw_shl, rw_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
        testBit_kmB k m j, testBit_kmB k m (j - 2 ^ m)]
      apply bool_ext
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hj : j < 2 ^ m
      · constructor
        · intro h
          rcases h with ⟨_, h⟩ | ⟨h1, _⟩
          · exact ⟨by omega, h⟩
          · omega
        · intro ⟨_, h⟩
          exact Or.inl ⟨hj, h⟩
      · obtain ⟨j0, rfl⟩ : ∃ j0, j = 2 ^ m + j0 := ⟨j - 2 ^ m, by omega⟩
        have hsub : 2 ^ m + j0 - 2 ^ m = j0 := by omega
        have hbit : j0 < 2 ^ m → (2 ^ m + j0).testBit k = j0.testBit k := by
          intro hj0
          rcases Nat.lt_or_gt_of_ne hmk with hlt | hgt
          · have hp : (2:Nat) ^ (m+1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
          · exact Nat.testBit_two_pow_add_gt hgt j0
        rw [hsub]
        constructor
        · intro h
          rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
          · omega
          · exact ⟨by omega, by rw [hbit h2]; exact h3⟩
        · intro ⟨h1, h2⟩
          have hj0 : j0 < 2 ^ m := by omega
          exact Or.inr ⟨by omega, hj0, by rw [← hbit hj0]; exact h2⟩

theorem pow16 : (2:Nat) ^ 16 = 65536 := by decide

theorem testBit_U16 (j : Nat) : U16.testBit j = decide (j < 65536) := by
  unfold U16
  rw [testBit_allBelow, pow16]

theorem testBit_Km (k j : Nat) : (Km k).testBit j = (decide (j < 65536) && j.testBit k) := by
  unfold Km
  rw [testBit_kmB, pow16]

/-- The hypotheses on the parameters (U, km) of the bit-parallel version. -/
structure BitCtx (U : Nat) (km : Nat → Nat) : Prop where
  hU : ∀ j, U.testBit j = decide (j < 65536)
  hkm : ∀ k j, (km k).testBit j = (decide (j < 65536) && j.testBit k)

theorem bitCtx_const : BitCtx U16 Km := ⟨testBit_U16, testBit_Km⟩

namespace BitCtx
variable {U : Nat} {km : Nat → Nat}

theorem u_true (bc : BitCtx U km) {j : Nat} (hj : j < 65536) : U.testBit j = true := by
  rw [bc.hU]; simp [hj]

theorem km_eq (bc : BitCtx U km) {j : Nat} (hj : j < 65536) (k : Nat) :
    (km k).testBit j = j.testBit k := by
  rw [bc.hkm]; simp [hj]

theorem compl (bc : BitCtx U km) {j : Nat} (hj : j < 65536) (X : Nat) :
    (U ^^^ X).testBit j = !X.testBit j := by
  rw [Nat.testBit_xor, bc.u_true hj]; simp

theorem free_iff (bc : BitCtx U km) {j : Nat} (hj : j < 65536) (v : Nat) :
    (freeM U km v).testBit j = true ↔ j.testBit v = false ∧ j.testBit (8 + v) = false := by
  unfold freeM
  simp only [rw_and, rw_xor, rw_add]
  rw [Nat.testBit_and, Bool.and_eq_true, bc.compl hj, bc.compl hj, bc.km_eq hj, bc.km_eq hj]
  simp

theorem cond_km (bc : BitCtx U km) {j : Nat} (hj : j < 65536) (c : Bool) (k : Nat) :
    (bif c then km k else U).testBit j = true ↔ (c = true → j.testBit k = true) := by
  cases c
  · rw [cond_f, bc.u_true hj]; simp
  · rw [cond_t, bc.km_eq hj]; simp

end BitCtx

/-! ### Numbering -/

/-- The hypotheses on the set A of active points and its number of elements n. -/
structure SelCtx (A n : Nat) : Prop where
  hA : A < 65536
  hn : n = cnt A 16
  h8 : n ≤ 8

namespace SelCtx
variable {A n : Nat}

theorem lt16 (sc : SelCtx A n) {v : Nat} (hv : v < n) : sel A 16 v < 16 :=
  (sel_spec A 16 v (by rw [← sc.hn]; exact hv)).1

theorem mem (sc : SelCtx A n) {v : Nat} (hv : v < n) : A.testBit (sel A 16 v) = true :=
  (sel_spec A 16 v (by rw [← sc.hn]; exact hv)).2.1

theorem rank (sc : SelCtx A n) {v : Nat} (hv : v < n) : cnt A (sel A 16 v) = v :=
  (sel_spec A 16 v (by rw [← sc.hn]; exact hv)).2.2

theorem inj (sc : SelCtx A n) {v v' : Nat} (hv : v < n) (hv' : v' < n)
    (h : sel A 16 v = sel A 16 v') : v = v' := by
  have h1 := sc.rank hv
  have h2 := sc.rank hv'
  rw [h] at h1
  omega

theorem surj (sc : SelCtx A n) {p : Nat} (hp : A.testBit p = true) : ∃ v, v < n ∧ sel A 16 v = p := by
  have hp16 := lt16_of_testBit sc.hA hp
  obtain ⟨h1, h2⟩ := sel_of_mem A 16 p hp16 hp
  exact ⟨cnt A p, by rw [sc.hn]; exact h1, h2⟩

end SelCtx

/-- The board mask of the stones represented by the bits off..off+n-1 of the pattern number j. -/
def extM (A off j n : Nat) : Nat :=
  orUpto (fun v => bif j.testBit (off + v) then bit (sel A 16 v) else 0) n

theorem extM_iff {A off j n p : Nat} :
    (extM A off j n).testBit p = true ↔ ∃ v, v < n ∧ j.testBit (off + v) = true ∧ sel A 16 v = p := by
  unfold extM
  rw [testBit_orUpto]
  constructor
  · intro ⟨v, hv, h⟩
    rw [testBit_cond_bit] at h
    exact ⟨v, hv, h⟩
  · intro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [testBit_cond_bit]; exact h⟩

theorem extM_sel {A n : Nat} (sc : SelCtx A n) (off j : Nat) {v : Nat} (hv : v < n) :
    (extM A off j n).testBit (sel A 16 v) = j.testBit (off + v) := by
  apply bool_ext
  rw [extM_iff]
  constructor
  · intro ⟨v', hv', h, hs⟩
    rw [← sc.inj hv' hv hs]
    exact h
  · intro h
    exact ⟨v, hv, h, rfl⟩

theorem extM_sub {A n : Nat} (sc : SelCtx A n) (off j : Nat) : Sub (extM A off j n) A := by
  intro p h
  obtain ⟨v, hv, _, hs⟩ := extM_iff.1 h
  rw [← hs]
  exact sc.mem hv

theorem extM_zero (A off n : Nat) : extM A off 0 n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.zero_testBit]
  cases h : (extM A off 0 n).testBit p with
  | false => rfl
  | true =>
    obtain ⟨v, _, h1, _⟩ := extM_iff.1 h
    rw [Nat.zero_testBit] at h1
    cases h1

/-- The bit position of this colour and that of the other colour: (0, 8) or (8, 0). -/
def OffPair (off offO : Nat) : Prop := (off = 0 ∧ offO = 8) ∨ (off = 8 ∧ offO = 0)

theorem occ_free {A n : Nat} (sc : SelCtx A n) {off offO : Nat} (ho : OffPair off offO) (j : Nat)
    {u : Nat} (hu : u < n) :
    (extM A off j n ||| extM A offO j n).testBit (sel A 16 u) = false ↔
      (j.testBit u = false ∧ j.testBit (8 + u) = false) := by
  rw [Nat.testBit_or, extM_sel sc off j hu, extM_sel sc offO j hu, Bool.or_eq_false_iff]
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Nat.zero_add]
  · rw [Nat.zero_add]
    exact And.comm

/-! ### The bit-parallel version of (V1) -/

theorem recFalse_true {st e A p u : Nat} (h : recFalse st e A p = true)
    (hl : (libs st e p).testBit u = true) (hu : u < 16) : A.testBit u = true := by
  unfold recFalse at h
  simp only [rw_and, rw_xor] at h
  rw [beq_true_iff] at h
  cases hA : A.testBit u with
  | true => rfl
  | false =>
    have hx : (65535 ^^^ A).testBit u = true := by
      rw [Nat.testBit_xor, testBit_ffff, hA]; simp [hu]
    have : (libs st e p &&& (65535 ^^^ A)).testBit u = true := by
      rw [Nat.testBit_and, hl, hx]; rfl
    rw [h, Nat.zero_testBit] at this
    cases this

/-- Common form of (V1): every false group has a liberty that is not a stone of D. -/
def V1Prop (st e A D : Nat) : Prop :=
  ∀ p, p < 16 → st.testBit p = true → recFalse st e A p = true →
    ∃ u, (libs st e p).testBit u = true ∧ u < 16 ∧ D.testBit u = false

theorem v1S_iff' {st e A D : Nat} (hD : D < 65536) : v1S st e A D = true ↔ V1Prop st e A D := by
  unfold v1S V1Prop
  simp only [rw_and, rw_xor]
  rw [allUpto_iff]
  constructor
  · intro h p hp hst hr
    have h1 := h p hp
    rw [tb_eq st p, hst, cond_t, hr, cond_t] at h1
    obtain ⟨u, hl, hc⟩ := nz_and_iff.1 h1
    obtain ⟨hu, hDu⟩ := (compl16_iff hD).1 hc
    exact ⟨u, hl, hu, hDu⟩
  · intro h p hp
    rw [tb_eq st p]
    cases hst : st.testBit p with
    | false => rw [cond_f]
    | true =>
      rw [cond_t]
      cases hr : recFalse st e A p with
      | false => rw [cond_f]
      | true =>
        rw [cond_t]
        obtain ⟨u, hl, hu, hDu⟩ := h p hp hst hr
        exact nz_and_iff.2 ⟨u, hl, (compl16_iff hD).2 ⟨hu, hDu⟩⟩

theorem v1P_iff {U : Nat} {km : Nat → Nat} (bc : BitCtx U km) {A n : Nat} (sc : SelCtx A n)
    (st e offO : Nat) {j : Nat} (hj : j < 65536) :
    (U ^^^ inv1P U km st e A offO n).testBit j = true ↔ V1Prop st e A (extM A offO j n) := by
  rw [bc.compl hj]
  have hinv : (inv1P U km st e A offO n).testBit j = true ↔
      ∃ p, p < 16 ∧ st.testBit p = true ∧ recFalse st e A p = true ∧
        ∀ v, v < n → (libs st e p).testBit (sel A 16 v) = true → j.testBit (offO + v) = true := by
    unfold inv1P
    simp only [rw_add]
    rw [testBit_orUpto]
    constructor
    · intro ⟨p, hp, h⟩
      rw [testBit_cond_zero, testBit_cond_zero, tb_eq, testBit_andUpto] at h
      refine ⟨p, hp, h.1, h.2.1, fun v hv hl => ?_⟩
      have h2 := h.2.2.2 v hv
      rw [tb_eq, bc.cond_km hj] at h2
      exact h2 hl
    · intro ⟨p, hp, h1, h2, h3⟩
      refine ⟨p, hp, ?_⟩
      rw [testBit_cond_zero, testBit_cond_zero, tb_eq, testBit_andUpto]
      refine ⟨h1, h2, bc.u_true hj, fun v hv => ?_⟩
      rw [tb_eq, bc.cond_km hj]
      exact h3 v hv
  constructor
  · intro h p hp hst hr
    apply Classical.byContradiction
    intro hno
    have hin : (inv1P U km st e A offO n).testBit j = true := by
      refine hinv.2 ⟨p, hp, hst, hr, fun v hv hl => ?_⟩
      cases hjv : j.testBit (offO + v) with
      | true => rfl
      | false =>
        refine absurd ⟨sel A 16 v, hl, sc.lt16 hv, ?_⟩ hno
        rw [extM_sel sc offO j hv]; exact hjv
    rw [hin] at h
    cases h
  · intro h
    cases hin : (inv1P U km st e A offO n).testBit j with
    | false => rfl
    | true =>
      obtain ⟨p, hp, hst, hr, hall⟩ := hinv.1 hin
      obtain ⟨u, hl, hu, hDu⟩ := h p hp hst hr
      obtain ⟨v, hv, hs⟩ := sc.surj (recFalse_true hr hl hu)
      rw [← hs] at hl hDu
      rw [extM_sel sc offO j hv, hall v hv hl] at hDu
      cases hDu

/-! ### The bit-parallel version of (V2) -/

/-- The board mask of the vertices v for which the pattern j belongs to a v. -/
def slice (A n : Nat) (a : Nat → Nat) (j : Nat) : Nat :=
  orUpto (fun v => bif (a v).testBit j then bit (sel A 16 v) else 0) n

theorem slice_iff {A n : Nat} {a : Nat → Nat} {j p : Nat} :
    (slice A n a j).testBit p = true ↔ ∃ v, v < n ∧ (a v).testBit j = true ∧ sel A 16 v = p := by
  unfold slice
  rw [testBit_orUpto]
  constructor
  · intro ⟨v, hv, h⟩
    rw [testBit_cond_bit] at h
    exact ⟨v, hv, h⟩
  · intro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [testBit_cond_bit]; exact h⟩

section Alive
variable {U : Nat} {km : Nat → Nat} {st e A off offO n j : Nat}

theorem aliveP_zero (U : Nat) (km : Nat → Nat) (st e A off n v : Nat) :
    aliveP U km st e A off n 0 v = km (off + v) &&&
      (bif tOf st e A (sel A 16 v) then U
       else orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u) then freeM U km u else 0) n) := by
  rw [aliveP]
  simp only [rw_and, rw_add]

theorem aliveP_succ (U : Nat) (km : Nat → Nat) (st e A off n r v : Nat) :
    aliveP U km st e A off n (r+1) v = aliveP U km st e A off n r v |||
      (km (off + v) &&&
        orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u)
                         then aliveP U km st e A off n r u else 0) n) := by
  rw [aliveP]
  simp only [rw_and, rw_or, rw_add]

theorem alive0_iff (bc : BitCtx U km) (hj : j < 65536) {v : Nat} :
    (aliveP U km st e A off n 0 v).testBit j = true ↔
      j.testBit (off + v) = true ∧
        (tOf st e A (sel A 16 v) = true ∨
          ∃ u, u < n ∧ (sOf st e A (sel A 16 v)).testBit (sel A 16 u) = true ∧
            j.testBit u = false ∧ j.testBit (8 + u) = false) := by
  rw [aliveP_zero, Nat.testBit_and, Bool.and_eq_true, bc.km_eq hj]
  cases ht : tOf st e A (sel A 16 v) with
  | true =>
    rw [cond_t, bc.u_true hj]
    simp
  | false =>
    rw [cond_f, testBit_orUpto]
    constructor
    · intro ⟨h1, u, hu, h⟩
      rw [testBit_cond_zero, tb_eq, bc.free_iff hj] at h
      exact ⟨h1, Or.inr ⟨u, hu, h.1, h.2⟩⟩
    · intro ⟨h1, h2⟩
      rcases h2 with h2 | ⟨u, hu, h3, h4⟩
      · cases h2
      · refine ⟨h1, u, hu, ?_⟩
        rw [testBit_cond_zero, tb_eq, bc.free_iff hj]
        exact ⟨h3, h4⟩

theorem aliveS_iff (bc : BitCtx U km) (hj : j < 65536) {r v : Nat} :
    (aliveP U km st e A off n (r+1) v).testBit j = true ↔
      (aliveP U km st e A off n r v).testBit j = true ∨
        (j.testBit (off + v) = true ∧
          ∃ u, u < n ∧ (sOf st e A (sel A 16 v)).testBit (sel A 16 u) = true ∧
            (aliveP U km st e A off n r u).testBit j = true) := by
  rw [aliveP_succ, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true, bc.km_eq hj,
    testBit_orUpto]
  constructor
  · intro h
    rcases h with h | ⟨h1, u, hu, h⟩
    · exact Or.inl h
    · rw [testBit_cond_zero, tb_eq] at h
      exact Or.inr ⟨h1, u, hu, h.1, h.2⟩
  · intro h
    rcases h with h | ⟨h1, u, hu, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, u, hu, ?_⟩
      rw [testBit_cond_zero, tb_eq]
      exact ⟨h2, h3⟩

theorem alive_km (bc : BitCtx U km) (hj : j < 65536) :
    ∀ r v, (aliveP U km st e A off n r v).testBit j = true → j.testBit (off + v) = true
  | 0, _, h => ((alive0_iff bc hj).1 h).1
  | r+1, v, h => by
    rcases (aliveS_iff bc hj).1 h with h | h
    · exact alive_km bc hj r v h
    · exact h.1

theorem slice_seed (bc : BitCtx U km) (sc : SelCtx A n) (ho : OffPair off offO) (hj : j < 65536) :
    slice A n (aliveP U km st e A off n 0) j =
      seedS st e A (extM A off j n) (extM A off j n ||| extM A offO j n) := by
  have hocc : extM A off j n ||| extM A offO j n < 65536 :=
    or_lt ((extM_sub sc off j).lt sc.hA) ((extM_sub sc offO j).lt sc.hA)
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_ext
  rw [slice_iff, seedS_spec]
  constructor
  · intro ⟨v, hv, h, hs⟩
    obtain ⟨h1, h2⟩ := (alive0_iff bc hj).1 h
    rw [← hs]
    refine ⟨sc.lt16 hv, by rw [extM_sel sc off j hv]; exact h1, ?_⟩
    rcases h2 with h2 | ⟨u, hu, h3, h4⟩
    · exact Or.inl h2
    · exact Or.inr (nz_and_iff.2 ⟨sel A 16 u, h3,
        (compl16_iff hocc).2 ⟨sc.lt16 hu, (occ_free sc ho j hu).2 h4⟩⟩)
  · intro ⟨_, hC, h⟩
    obtain ⟨v, hv, h1, hs⟩ := extM_iff.1 hC
    refine ⟨v, hv, (alive0_iff bc hj).2 ⟨h1, ?_⟩, hs⟩
    rw [hs]
    rcases h with h | h
    · exact Or.inl h
    · obtain ⟨s, hs1, hs2⟩ := nz_and_iff.1 h
      obtain ⟨_, hocc'⟩ := (compl16_iff hocc).1 hs2
      obtain ⟨u, hu, hsu⟩ := sc.surj (sOf_iff.1 hs1).2
      rw [← hsu] at hs1 hocc'
      exact Or.inr ⟨u, hu, hs1, (occ_free sc ho j hu).1 hocc'⟩

theorem slice_step (bc : BitCtx U km) (sc : SelCtx A n) (hj : j < 65536) (r : Nat) :
    slice A n (aliveP U km st e A off n (r+1)) j =
      stepS st e A (extM A off j n) (slice A n (aliveP U km st e A off n r) j) := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_ext
  rw [slice_iff, stepS_spec]
  constructor
  · intro ⟨v, hv, h, hs⟩
    rw [← hs]
    rcases (aliveS_iff bc hj).1 h with h | ⟨h1, u, hu, h2, h3⟩
    · exact Or.inl (slice_iff.2 ⟨v, hv, h, rfl⟩)
    · exact Or.inr ⟨sc.lt16 hv, by rw [extM_sel sc off j hv]; exact h1,
        nz_and_iff.2 ⟨sel A 16 u, h2, slice_iff.2 ⟨u, hu, h3, rfl⟩⟩⟩
  · intro h
    rcases h with h | ⟨_, hC, hn⟩
    · obtain ⟨v, hv, h1, hs⟩ := slice_iff.1 h
      exact ⟨v, hv, (aliveS_iff bc hj).2 (Or.inl h1), hs⟩
    · obtain ⟨v, hv, h1, hs⟩ := extM_iff.1 hC
      obtain ⟨s, hs1, hs2⟩ := nz_and_iff.1 hn
      obtain ⟨u, hu, h3, hsu⟩ := slice_iff.1 hs2
      refine ⟨v, hv, (aliveS_iff bc hj).2 (Or.inr ⟨h1, u, hu, ?_, h3⟩), hs⟩
      rw [hs, hsu]
      exact hs1

theorem slice_itn (bc : BitCtx U km) (sc : SelCtx A n) (ho : OffPair off offO) (hj : j < 65536) :
    ∀ r, slice A n (aliveP U km st e A off n r) j =
      itn (stepS st e A (extM A off j n)) r
        (seedS st e A (extM A off j n) (extM A off j n ||| extM A offO j n))
  | 0 => by rw [itn_zero]; exact slice_seed bc sc ho hj
  | r+1 => by rw [itn_succ', ← slice_itn bc sc ho hj r]; exact slice_step bc sc hj r

end Alive

/-! ### Set of valid patterns = scalar static validity -/

section Valid
variable {U : Nat} {km : Nat → Nat} {A off offO n j : Nat}

theorem v2P_iff (bc : BitCtx U km) (sc : SelCtx A n) (ho : OffPair off offO) (st e : Nat)
    (hj : j < 65536) :
    (andUpto U (fun v => (U ^^^ km (off + v)) ||| aliveP U km st e A off n 7 v) n).testBit j =
      v2S st e A (extM A off j n) (extM A off j n ||| extM A offO j n) := by
  apply bool_ext
  unfold v2S
  rw [testBit_andUpto, beq_true_iff, ← slice_itn bc sc ho hj 7]
  constructor
  · intro ⟨_, h⟩
    apply Nat.eq_of_testBit_eq
    intro p
    apply bool_ext
    rw [slice_iff, extM_iff]
    constructor
    · intro ⟨v, hv, h1, hs⟩
      exact ⟨v, hv, alive_km bc hj 7 v h1, hs⟩
    · intro ⟨v, hv, h1, hs⟩
      have h2 := h v hv
      rw [Nat.testBit_or, bc.compl hj, bc.km_eq hj, h1] at h2
      exact ⟨v, hv, by simpa using h2, hs⟩
  · intro heq
    refine ⟨bc.u_true hj, fun v hv => ?_⟩
    rw [Nat.testBit_or, bc.compl hj, bc.km_eq hj]
    cases h1 : j.testBit (off + v) with
    | false => rfl
    | true =>
      have hC : (extM A off j n).testBit (sel A 16 v) = true := by
        rw [extM_sel sc off j hv]; exact h1
      rw [← heq] at hC
      obtain ⟨v', hv', h2, hs⟩ := slice_iff.1 hC
      rw [sc.inj hv' hv hs] at h2
      rw [h2]
      rfl

theorem vColP_slice (bc : BitCtx U km) (sc : SelCtx A n) (ho : OffPair off offO) (st e : Nat)
    (hj : j < 65536) :
    (vColP U km st e A off offO n).testBit j = vColS st e A (extM A off j n) (extM A offO j n) := by
  have h1 : (U ^^^ inv1P U km st e A offO n).testBit j = v1S st e A (extM A offO j n) :=
    bool_ext (by rw [v1P_iff bc sc st e offO hj, v1S_iff' ((extM_sub sc offO j).lt sc.hA)])
  unfold vColP vColS
  simp only [rw_and, rw_or, rw_xor, rw_add]
  rw [Nat.testBit_and, cond_false_eq_and, v2P_iff bc sc ho st e hj, h1]

theorem validP_slice (bc : BitCtx U km) (sc : SelCtx A n) (b w : Nat) (hj : j < 65536) :
    (validP U km b w A n).testBit j = validS b w A (extM A 0 j n) (extM A 8 j n) := by
  unfold validP validS
  rw [rw_and, Nat.testBit_and, cond_false_eq_and,
    vColP_slice bc sc (Or.inl ⟨rfl, rfl⟩) _ _ hj, vColP_slice bc sc (Or.inr ⟨rfl, rfl⟩) _ _ hj]

end Valid

/-! ### Pattern numbers and placing one more stone -/

/-- Invariant of a pattern number: it has 16 bits, uses only the vertices 0..n-1, and the two colours do not overlap. -/
structure PatOK (n j : Nat) : Prop where
  lt : j < 65536
  rng : ∀ i, j.testBit i = true → i < n ∨ (8 ≤ i ∧ i < 8 + n)
  disj : ∀ v, v < n → j.testBit v = true → j.testBit (8 + v) = true → False

theorem patOK_zero (n : Nat) : PatOK n 0 :=
  ⟨(by decide), fun i h => (by rw [Nat.zero_testBit] at h; cases h),
   fun v _ h _ => (by rw [Nat.zero_testBit] at h; cases h)⟩

theorem patOK_child {n j v k : Nat} (h : PatOK n j) (h8 : n ≤ 8) (hv : v < n)
    (hf1 : j.testBit v = false) (hf2 : j.testBit (8 + v) = false) (hk : k = v ∨ k = 8 + v) :
    PatOK n (2 ^ k + j) := by
  have hjk : j.testBit k = false := by
    rcases hk with hk | hk
    · rw [hk]; exact hf1
    · rw [hk]; exact hf2
  have hb : ∀ i, (2 ^ k + j).testBit i = (decide (i = k) || j.testBit i) := testBit_pow_add hjk
  refine ⟨?_, ?_, ?_⟩
  · apply lt_65536_of_testBit
    intro i hi
    rw [hb, testBit_of_lt16 h.lt hi]
    have hne : ¬ i = k := by omega
    simp [hne]
  · intro i hi
    rw [hb, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · omega
    · exact h.rng i hi
  · intro v' hv' h1 h2
    rw [hb, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
    by_cases hvv : v' = v
    · rw [hvv] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · omega
        · rw [hf2] at h2; cases h2
      · rw [hf1] at h1; cases h1
    · have e1 : ¬ v' = k := by omega
      have e2 : ¬ 8 + v' = k := by omega
      rcases h1 with h1 | h1
      · exact e1 h1
      · rcases h2 with h2 | h2
        · exact e2 h2
        · exact h.disj v' hv' h1 h2

/-- If the new number is a valid pattern, the vertex whose bit was set was vacant before. -/
theorem free_of_child {n j v k : Nat} (hk : k = v ∨ k = 8 + v) (hjk : j.testBit k = false)
    (hp' : PatOK n (2 ^ k + j)) (hv : v < n) : j.testBit v = false ∧ j.testBit (8 + v) = false := by
  have hb := testBit_pow_add hjk
  have hd := hp'.disj v hv
  rw [hb, hb] at hd
  rcases hk with hk | hk
  · rw [hk] at hjk hd
    refine ⟨hjk, ?_⟩
    cases h2 : j.testBit (8 + v) with
    | false => rfl
    | true => exact (hd (by simp) (by rw [h2]; simp)).elim
  · rw [hk] at hjk hd
    refine ⟨?_, hjk⟩
    cases h1 : j.testBit v with
    | false => rfl
    | true => exact (hd (by rw [h1]; simp) (by simp)).elim

theorem offOf_or (blk : Bool) (v : Nat) : offOf blk + v = v ∨ offOf blk + v = 8 + v := by
  cases blk
  · exact Or.inr rfl
  · exact Or.inl (Nat.zero_add v)

theorem extM_child_same {A n : Nat} (_ : SelCtx A n) {off j v0 : Nat} (hv0 : v0 < n)
    (hjk : j.testBit (off + v0) = false) :
    extM A off (2 ^ (off + v0) + j) n = extM A off j n ||| bit (sel A 16 v0) := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_ext
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq, extM_iff, extM_iff]
  constructor
  · intro ⟨v, hv, h, hs⟩
    rw [testBit_pow_add hjk, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have hvv : v = v0 := by omega
      rw [hvv] at hs
      exact Or.inr hs
    · exact Or.inl ⟨v, hv, h, hs⟩
  · intro h
    rcases h with ⟨v, hv, h, hs⟩ | h
    · exact ⟨v, hv, by rw [testBit_pow_add hjk, h]; simp, hs⟩
    · exact ⟨v0, hv0, by rw [testBit_pow_add hjk]; simp, h⟩

theorem extM_child_other {A n : Nat} {off off' j v0 : Nat} (h8 : n ≤ 8) (hv0 : v0 < n)
    (ho : OffPair off off') (hjk : j.testBit (off' + v0) = false) :
    extM A off (2 ^ (off' + v0) + j) n = extM A off j n := by
  have hb : ∀ v, v < n → (2 ^ (off' + v0) + j).testBit (off + v) = j.testBit (off + v) := by
    intro v hv
    rw [testBit_pow_add hjk]
    have hne : ¬ off + v = off' + v0 := by
      rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    simp [hne]
  apply Nat.eq_of_testBit_eq
  intro p
  apply bool_ext
  rw [extM_iff, extM_iff]
  constructor
  · intro ⟨v, hv, h, hs⟩
    rw [hb v hv] at h
    exact ⟨v, hv, h, hs⟩
  · intro ⟨v, hv, h, hs⟩
    exact ⟨v, hv, by rw [hb v hv]; exact h, hs⟩

/-- Setting a bit of the number is placing a stone on the pattern (putM). -/
theorem ext_put {A n : Nat} (sc : SelCtx A n) (blk : Bool) {j v : Nat} (hv : v < n)
    (hjk : j.testBit (offOf blk + v) = false) :
    extM A 0 (2 ^ (offOf blk + v) + j) n = (putM (extM A 0 j n) (extM A 8 j n) blk (sel A 16 v)).1 ∧
    extM A 8 (2 ^ (offOf blk + v) + j) n = (putM (extM A 0 j n) (extM A 8 j n) blk (sel A 16 v)).2 := by
  cases blk
  · have h8 : offOf false = 8 := rfl
    rw [h8] at hjk ⊢
    exact ⟨extM_child_other sc.h8 hv (Or.inl ⟨rfl, rfl⟩) hjk, extM_child_same sc hv hjk⟩
  · have h0 : offOf true = 0 := rfl
    rw [h0] at hjk ⊢
    exact ⟨extM_child_same sc hv hjk, extM_child_other sc.h8 hv (Or.inr ⟨rfl, rfl⟩) hjk⟩

/-! ### Level-by-level computation -/

theorem loseAt_zero (U : Nat) (km : Nat → Nat) (V n : Nat) (blk : Bool) (R : Nat) :
    loseAt U km V n 0 blk R = V &&& R := by
  rw [loseAt, rw_and]

theorem loseAt_succ (U : Nat) (km : Nat → Nat) (V n f : Nat) (blk : Bool) (R : Nat) :
    loseAt U km V n (f+1) blk R = (V &&& R) &&&
      (U ^^^ shadow km (loseAt U km V n f (!blk) (reachNext U km R (offOf blk) n)) (offOf blk) n) := by
  rw [loseAt]
  simp only [rw_and, rw_xor]

theorem reach_iff {U : Nat} {km : Nat → Nat} {R off n j' : Nat} :
    (reachNext U km R off n).testBit j' = true ↔
      ∃ v, v < n ∧ 2 ^ (off + v) ≤ j' ∧ R.testBit (j' - 2 ^ (off + v)) = true ∧
        (freeM U km v).testBit (j' - 2 ^ (off + v)) = true := by
  unfold reachNext
  simp only [rw_and, rw_shl, rw_pow, rw_add]
  rw [testBit_orUpto]
  constructor
  · intro ⟨v, hv, h⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
      Bool.and_eq_true] at h
    exact ⟨v, hv, h.1, h.2.1, h.2.2⟩
  · intro ⟨v, hv, h1, h2, h3⟩
    refine ⟨v, hv, ?_⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨h1, h2, h3⟩

theorem shadow_iff {km : Nat → Nat} {L off n j : Nat} :
    (shadow km L off n).testBit j = true ↔
      ∃ v, v < n ∧ L.testBit (2 ^ (off + v) + j) = true ∧
        (km (off + v)).testBit (2 ^ (off + v) + j) = true := by
  unfold shadow
  simp only [rw_and, rw_shr, rw_pow, rw_add]
  rw [testBit_orUpto]
  constructor
  · intro ⟨v, hv, h⟩
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true] at h
    exact ⟨v, hv, h⟩
  · intro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true]; exact h⟩

theorem loseAt_sub {U : Nat} {km : Nat → Nat} {V n f : Nat} {blk : Bool} {R j : Nat}
    (h : (loseAt U km V n f blk R).testBit j = true) : R.testBit j = true := by
  cases f with
  | zero =>
    rw [loseAt_zero, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  | succ f =>
    rw [loseAt_succ, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.2

/-- Bit j of the losing set of each depth is the value of the scalar minimax. -/
theorem loseAt_eq {U : Nat} {km : Nat → Nat} (bc : BitCtx U km) {A n : Nat} (sc : SelCtx A n)
    (b w V : Nat)
    (hV : ∀ j, j < 65536 → V.testBit j = validS b w A (extM A 0 j n) (extM A 8 j n)) :
    ∀ (f : Nat) (blk : Bool) (R : Nat), (∀ j, R.testBit j = true → PatOK n j) →
      ∀ j, R.testBit j = true →
        (loseAt U km V n f blk R).testBit j = loseS b w A f blk (extM A 0 j n) (extM A 8 j n)
  | 0, blk, R, hInv, j, hR => by
    rw [loseAt_zero, Nat.testBit_and, hR, Bool.and_true, hV j (hInv j hR).lt, loseS_zero]
  | f+1, blk, R, hInv, j, hR => by
    have hj := (hInv j hR).lt
    have hInv' : ∀ j', (reachNext U km R (offOf blk) n).testBit j' = true → PatOK n j' := by
      intro j' h
      obtain ⟨v, hv, hle, hR', hfree⟩ := reach_iff.1 h
      have hp0 := hInv _ hR'
      obtain ⟨hf1, hf2⟩ := (bc.free_iff hp0.lt v).1 hfree
      have hc := patOK_child hp0 sc.h8 hv hf1 hf2 (offOf_or blk v)
      have he : 2 ^ (offOf blk + v) + (j' - 2 ^ (offOf blk + v)) = j' := by omega
      rw [he] at hc
      exact hc
    have ih := loseAt_eq bc sc b w V hV f (!blk) _ hInv'
    rw [loseAt_succ, loseS_succ, Nat.testBit_and, Nat.testBit_and, hR, Bool.and_true, hV j hj,
      bc.compl hj, cond_false_eq_and]
    congr 1
    apply not_eq_of_iff
    rw [shadow_iff, allUpto_false_iff]
    constructor
    · intro ⟨v, hv, hL, hkm⟩
      have hR' := loseAt_sub hL
      have hp' := hInv' _ hR'
      rw [bc.km_eq hp'.lt, Nat.testBit_two_pow_add_eq] at hkm
      have hjk : j.testBit (offOf blk + v) = false := by simpa using hkm
      obtain ⟨hf1, hf2⟩ := free_of_child (offOf_or blk v) hjk hp' hv
      have hih := ih _ hR'
      obtain ⟨e1, e2⟩ := ext_put sc blk hv hjk
      rw [hL, e1, e2] at hih
      refine ⟨sel A 16 v, sc.lt16 hv, ?_⟩
      rw [tb_eq A (sel A 16 v), sc.mem hv, cond_t,
        tb_eq (extM A 0 j n ||| extM A 8 j n) (sel A 16 v),
        (occ_free sc (Or.inl ⟨rfl, rfl⟩) j hv).2 ⟨hf1, hf2⟩, cond_f, ← hih]
      rfl
    · intro ⟨p, hp, hg⟩
      cases hAp : A.testBit p with
      | false => rw [tb_eq A p, hAp, cond_f] at hg; cases hg
      | true =>
        rw [tb_eq A p, hAp, cond_t] at hg
        cases hocc : (extM A 0 j n ||| extM A 8 j n).testBit p with
        | true => rw [tb_eq (extM A 0 j n ||| extM A 8 j n) p, hocc, cond_t] at hg; cases hg
        | false =>
          rw [tb_eq (extM A 0 j n ||| extM A 8 j n) p, hocc, cond_f] at hg
          have hlt : loseS b w A f (!blk) (putM (extM A 0 j n) (extM A 8 j n) blk p).1
              (putM (extM A 0 j n) (extM A 8 j n) blk p).2 = true := by simpa using hg
          obtain ⟨v, hv, hs⟩ := sc.surj hAp
          rw [← hs] at hocc hlt
          obtain ⟨hf1, hf2⟩ := (occ_free sc (Or.inl ⟨rfl, rfl⟩) j hv).1 hocc
          have hjk : j.testBit (offOf blk + v) = false := by
            rcases offOf_or blk v with h | h
            · rw [h]; exact hf1
            · rw [h]; exact hf2
          have hR' : (reachNext U km R (offOf blk) n).testBit (2 ^ (offOf blk + v) + j) = true := by
            refine reach_iff.2 ⟨v, hv, Nat.le_add_right _ _, ?_, ?_⟩
            · rw [Nat.add_sub_cancel_left]; exact hR
            · rw [Nat.add_sub_cancel_left]; exact (bc.free_iff hj v).2 ⟨hf1, hf2⟩
          have hp' := hInv' _ hR'
          obtain ⟨e1, e2⟩ := ext_put sc blk hv hjk
          have hih := ih _ hR'
          rw [e1, e2, hlt] at hih
          refine ⟨v, hv, hih, ?_⟩
          rw [bc.km_eq hp'.lt, Nat.testBit_two_pow_add_eq, hjk]
          rfl

/-- At the root the bit-parallel version and the scalar version give the same value. -/
theorem rootP_eq {U : Nat} {km : Nat → Nat} (bc : BitCtx U km) {A n : Nat} (sc : SelCtx A n)
    (b w : Nat) (blk : Bool) : rootP U km b w A n blk = loseS b w A n blk 0 0 := by
  unfold rootP
  rw [tb_eq]
  have hInv : ∀ j, (1:Nat).testBit j = true → PatOK n j := by
    intro j h
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rw [h]
    exact patOK_zero n
  have h := loseAt_eq bc sc b w (validP U km b w A n) (fun j hj => validP_slice bc sc b w hj)
    n blk 1 hInv 0 (by decide)
  rw [h, extM_zero, extM_zero]

/-! ### Conclusion: bit-parallel T6 = scalar T6 -/

theorem t6MoverLoses_eq (b w : Nat) (blk : Bool) : t6MoverLoses b w blk = t6MoverLosesS b w blk := by
  unfold t6MoverLoses t6MoverLosesS
  cases hble : Nat.ble (cnt (activeMask b w) 16) 8 with
  | false => rw [cond_f, cond_f]
  | true =>
    rw [cond_t, cond_t]
    exact rootP_eq bitCtx_const ⟨active_lt b w, rfl, Nat.le_of_ble_eq_true hble⟩ b w blk

theorem t6MoverWins_eq (b w : Nat) (blk : Bool) : t6MoverWins b w blk = t6MoverWinsS b w blk := by
  unfold t6MoverWins t6MoverWinsS
  cases hble : Nat.ble (cnt (activeMask b w) 16) 8 with
  | false => rw [cond_f, cond_f]
  | true =>
    rw [cond_t, cond_t,
      rootP_eq bitCtx_const ⟨active_lt b w, rfl, Nat.le_of_ble_eq_true hble⟩ b w blk]

end NoGo4
