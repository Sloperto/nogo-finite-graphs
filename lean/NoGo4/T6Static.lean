/-
NoGo4.T6Static -- the static validity theorem (first part of step 1 of T6).

Whether the board obtained from a valid board (b, w) by placing additional stones (cb, cw) on its active points is valid
is decided by the data read from the original board (liberties libs of the groups, support sets supp) and the pattern (cb, cw) alone:

  validS_eq : validS b w A cb cw = valid (b ||| cb) (w ||| cw)

Moreover a legal move stays legal when stones are removed (valid_mono), so every legal move of the board with additional stones is an active point (legal_persist).
-/
import NoGo4.Loops
import NoGo4.StepSound
namespace NoGo4

theorem not_of_sub {X A s : Nat} (h : Sub X A) (hA : A.testBit s = false) : X.testBit s = false := by
  cases hx : X.testBit s with
  | false => rfl
  | true => have := h s hx; rw [hA] at this; cases this

theorem sub_or_mid (x y z : Nat) : Sub (x ||| z) ((x ||| y) ||| z) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

/-- The vacancy mask in the primitive form written in the definitions is emp.
    (Proved by rfl, the kernel would unfold Nat.xor rather than emp first and fall into a deep recursion.) -/
theorem emp_raw (b w : Nat) : Nat.xor 0xFFFF (Nat.lor b w) = emp b w := by
  unfold emp
  rw [rw_xor, rw_or]

theorem emp_spec {b w : Nat} (hok : OkM b w) {i : Nat} (h : (emp b w).testBit i = true) :
    i < 16 ∧ b.testBit i = false ∧ w.testBit i = false := by
  rw [testBit_emp hok] at h
  cases hb : b.testBit i <;> cases hw : w.testBit i <;> simp_all

/-! ### Validity is preserved when stones are removed -/

/-- A path inside st' is a path inside st, or the first point where it leaves st (a point of e) is a liberty. -/
theorem reach_restrict {st st' e : Nat}
    (hnew : ∀ s, s < 16 → st'.testBit s = true → st.testBit s = false → e.testBit s = true) :
    ∀ {p t : Nat}, Reach st' p t → Reach st p t ∨ HasLibM st e p := by
  intro p t h
  induction h with
  | refl => exact Or.inl (Reach.refl _)
  | @step q r h1 hadj hr ih =>
    rcases ih with ih | ih
    · cases hs : st.testBit r with
      | true => exact Or.inl (Reach.step ih hadj hs)
      | false => exact Or.inr ⟨q, r, ih, hadj, hnew r hadj.lt_right hr hs⟩
    · exact Or.inr ih

theorem aliveM_mono {st st' e e' : Nat} (hs : Sub st st')
    (he : ∀ s, s < 16 → e'.testBit s = true → e.testBit s = true)
    (hnew : ∀ s, s < 16 → st'.testBit s = true → st.testBit s = false → e.testBit s = true)
    (h : AliveM st' e') : AliveM st e := by
  intro s hs1
  obtain ⟨t, x, hr, hadj, hx⟩ := h s (hs s hs1)
  rcases reach_restrict hnew hr with h1 | h1
  · exact ⟨t, x, h1, hadj, he x hadj.lt_right hx⟩
  · exact h1

/-- Removing stones from a valid board leaves it valid. -/
theorem valid_mono {b w b' w' : Nat} (h' : OkM b' w') (hb : Sub b b') (hw : Sub w w')
    (hv : valid b' w' = true) : OkM b w ∧ valid b w = true := by
  have hok : OkM b w := ⟨hb.lt h'.hb, hw.lt h'.hw,
    and_eq_zero_of (fun i hi => by
      cases hwi : w.testBit i with
      | false => rfl
      | true => have := disj_bit h'.disj (hb i hi); rw [hw i hwi] at this; cases this)⟩
  refine ⟨hok, ?_⟩
  rw [valid_iff_alive h'] at hv
  rw [valid_iff_alive hok]
  have he : ∀ s, s < 16 → (emp b' w').testBit s = true → (emp b w).testBit s = true := by
    intro s hs h
    rw [emp_iff h' hs] at h
    rw [emp_iff hok hs]
    exact ⟨not_of_sub hb h.1, not_of_sub hw h.2⟩
  constructor
  · refine aliveM_mono hb he (fun s hs h1 h0 => ?_) hv.1
    rw [emp_iff hok hs]
    exact ⟨h0, not_of_sub hw (disj_bit h'.disj h1)⟩
  · refine aliveM_mono hw he (fun s hs h1 h0 => ?_) hv.2
    rw [emp_iff hok hs]
    refine ⟨not_of_sub hb ?_, h0⟩
    cases hbs : b'.testBit s with
    | false => rfl
    | true => have := disj_bit h'.disj hbs; rw [h1] at this; cases this

/-! ### Active points -/

theorem active_iff {b w q : Nat} :
    (activeMask b w).testBit q = true ↔
      q < 16 ∧ (legalAt b w true q = true ∨ legalAt b w false q = true) := by
  unfold activeMask
  rw [rw_or, Nat.testBit_or, testBit_legalMask, testBit_legalMask, Bool.or_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2⟩
  · intro ⟨h1, h2⟩
    rcases h2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

theorem active_lt (b w : Nat) : activeMask b w < 65536 := by
  unfold activeMask
  rw [rw_or]
  exact or_lt (legalMask_lt b w true) (legalMask_lt b w false)

theorem active_sub_emp {b w : Nat} (hok : OkM b w) : Sub (activeMask b w) (emp b w) := by
  intro q hq
  obtain ⟨hq16, h⟩ := active_iff.1 hq
  have hemp : (b ||| w).testBit q = false := by
    rcases h with h | h
    · exact legalAt_empty h
    · exact legalAt_empty h
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hemp
  rw [emp_iff hok hq16]
  exact hemp

/-- The masks with disjoint additional stones on active points are again a board. -/
theorem okM_ext {b w A cb cw : Nat} (hok : OkM b w) (hA : A < 65536) (hAe : Sub A (emp b w))
    (hcb : Sub cb A) (hcw : Sub cw A) (hd : cb &&& cw = 0) : OkM (b ||| cb) (w ||| cw) :=
  ⟨or_lt hok.hb (hcb.lt hA), or_lt hok.hw (hcw.lt hA),
    and_eq_zero_of (fun i hi => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      rcases hi with hi | hi
      · refine ⟨disj_bit hok.disj hi, ?_⟩
        cases hc : cw.testBit i with
        | false => rfl
        | true => have := (emp_spec hok (hAe i (hcw i hc))).2.1; rw [hi] at this; cases this
      · exact ⟨(emp_spec hok (hAe i (hcb i hi))).2.2, disj_bit hd hi⟩)⟩

/-- A legal move of the board with additional stones is legal on the original board as well: it is an active point. -/
theorem legal_persist {b w cb cw : Nat} (hok' : OkM (b ||| cb) (w ||| cw))
    {blk : Bool} {q : Nat} (hq : q < 16) (h : legalAt (b ||| cb) (w ||| cw) blk q = true) :
    (activeMask b w).testBit q = true := by
  have hemp' := legalAt_empty h
  have hval' := legalAt_valid h
  have hemp : (b ||| w).testBit q = false := by
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or] at hemp'
    rw [Nat.testBit_or]
    cases hb : b.testBit q <;> cases hw : w.testBit q <;> simp_all
  have hokp := hok'.put blk hq hemp'
  have hsub : Sub (putM b w blk q).1 (putM (b ||| cb) (w ||| cw) blk q).1 ∧
      Sub (putM b w blk q).2 (putM (b ||| cb) (w ||| cw) blk q).2 := by
    cases blk
    · exact ⟨sub_or_left b cb, sub_or_mid w cw (bit q)⟩
    · exact ⟨sub_or_mid b cb (bit q), sub_or_left w cw⟩
  have hleg : legalAt b w blk q = true := by
    rw [legalAt_eq, hemp]
    simp only [Bool.not_false, Bool.true_and]
    exact (valid_mono hokp hsub.1 hsub.2 hval').2
  refine active_iff.2 ⟨hq, ?_⟩
  cases blk
  · exact Or.inr hleg
  · exact Or.inl hleg

/-! ### The meaning of libs and supp -/

theorem libs_spec {st e p s : Nat} (hp : p < 16) :
    (libs st e p).testBit s = true ↔ e.testBit s = true ∧ ∃ q, Reach st p q ∧ AdjN q s := by
  unfold libs
  rw [rw_and, Nat.testBit_and, Bool.and_eq_true]
  have hb : bit p < 65536 := bit_lt hp
  have hg : grow 16 st (bit p) < 65536 := grow_lt hb
  constructor
  · intro ⟨h1, h2⟩
    have hs : s < 16 := lt16_of_testBit (nbr_lt hg) h1
    obtain ⟨q, hadj, hq⟩ := (nbr_spec hg hs).1 h1
    obtain ⟨p', hp', hr⟩ := grow_sound hb hq
    rw [testBit_bit] at hp'
    have hpp : p = p' := by simpa using hp'
    rw [← hpp] at hr
    exact ⟨h2, q, hr, hadj⟩
  · intro ⟨h2, q, hr, hadj⟩
    have hpb : (bit p).testBit p = true := by rw [testBit_bit]; simp
    exact ⟨(nbr_spec hg hadj.lt_right).2 ⟨q, hadj, grow_complete hb hpb hr⟩, h2⟩

theorem libs_lt16 {st e p u : Nat} (hp : p < 16) (h : (libs st e p).testBit u = true) : u < 16 := by
  obtain ⟨_, q, _, ha⟩ := (libs_spec hp).1 h
  exact ha.lt_right

theorem nbr_bit_iff {v s : Nat} (hv : v < 16) : (nbr (bit v)).testBit s = true ↔ AdjN v s := by
  constructor
  · intro h
    have hs := lt16_of_testBit (nbr_lt (bit_lt hv)) h
    obtain ⟨q, hadj, hq⟩ := (nbr_spec (bit_lt hv) hs).1 h
    rw [testBit_bit] at hq
    have hvq : v = q := by simpa using hq
    rw [hvq]; exact hadj
  · intro h
    have hvb : (bit v).testBit v = true := by rw [testBit_bit]; simp
    exact (nbr_spec (bit_lt hv) h.lt_right).2 ⟨v, h, hvb⟩

theorem supp_spec {st e v s : Nat} (hv : v < 16) :
    (supp st e v).testBit s = true ↔
      AdjN v s ∨ ∃ p, p < 16 ∧ st.testBit p = true ∧ (libs st e p).testBit v = true ∧
        (libs st e p).testBit s = true := by
  unfold supp
  rw [rw_or, Nat.testBit_or, Bool.or_eq_true, testBit_orUpto, nbr_bit_iff hv]
  constructor
  · intro h
    rcases h with h | ⟨p, hp, h⟩
    · exact Or.inl h
    · rw [testBit_cond_zero, testBit_cond_zero, tb_eq, tb_eq] at h
      exact Or.inr ⟨p, hp, h.1, h.2.1, h.2.2⟩
  · intro h
    rcases h with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨p, hp, ?_⟩
      rw [testBit_cond_zero, testBit_cond_zero, tb_eq, tb_eq]
      exact ⟨h1, h2, h3⟩

/-- A point s of the support set of v touches the group of v on the board with the additional stones. -/
theorem supp_reach {st e C v s : Nat} (hv : v < 16) (h : (supp st e v).testBit s = true) :
    ∃ q, Reach (st ||| C) v q ∧ AdjN q s := by
  rcases (supp_spec hv).1 h with h | ⟨p, hp, hst, hlv, hls⟩
  · exact ⟨v, Reach.refl v, h⟩
  · obtain ⟨_, q1, hr1, ha1⟩ := (libs_spec hp).1 hlv
    obtain ⟨_, q2, hr2, ha2⟩ := (libs_spec hp).1 hls
    have hq1 : st.testBit q1 = true := hr1.mem hst
    have h12 : Reach st q1 q2 := (hr1.symm hst).trans hr2
    exact ⟨q2, Reach.head ha1.symm (sub_or_left st C q1 hq1) (h12.mono (sub_or_left st C)), ha2⟩

theorem tOf_iff {st e A v : Nat} (hA : A < 65536) :
    tOf st e A v = true ↔
      ∃ s, s < 16 ∧ (supp st e v).testBit s = true ∧ e.testBit s = true ∧ A.testBit s = false := by
  unfold tOf
  simp only [rw_and, rw_xor]
  rw [nz_and_iff]
  constructor
  · intro ⟨s, h1, h2⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    obtain ⟨hs, hAs⟩ := (compl16_iff hA).1 h2
    exact ⟨s, hs, h1.1, h1.2, hAs⟩
  · intro ⟨s, hs, h1, h2, h3⟩
    exact ⟨s, by rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨h1, h2⟩, (compl16_iff hA).2 ⟨hs, h3⟩⟩

theorem sOf_iff {st e A v s : Nat} :
    (sOf st e A v).testBit s = true ↔ (supp st e v).testBit s = true ∧ A.testBit s = true := by
  unfold sOf
  rw [rw_and, Nat.testBit_and, Bool.and_eq_true]

theorem recFalse_false {st e A p : Nat} (hA : A < 65536) (h : recFalse st e A p = false) :
    ∃ u, (libs st e p).testBit u = true ∧ u < 16 ∧ A.testBit u = false := by
  unfold recFalse at h
  simp only [rw_and, rw_xor] at h
  rw [beq_false_iff] at h
  obtain ⟨u, hu⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hu
  obtain ⟨hs, hAs⟩ := (compl16_iff hA).1 hu.2
  exact ⟨u, hu.1, hs, hAs⟩

/-! ### Components of static validity -/

theorem v1S_iff {st e A D : Nat} (hA : A < 65536) (hD : D < 65536) (hDA : Sub D A) :
    v1S st e A D = true ↔
      ∀ p, p < 16 → st.testBit p = true → ∃ u, (libs st e p).testBit u = true ∧ D.testBit u = false := by
  unfold v1S
  simp only [rw_and, rw_xor]
  rw [allUpto_iff]
  constructor
  · intro h p hp hst
    have h1 := h p hp
    rw [tb_eq, hst] at h1
    simp only [cond_t] at h1
    cases hr : recFalse st e A p with
    | true =>
      rw [hr] at h1
      simp only [cond_t] at h1
      obtain ⟨u, hl, hc⟩ := nz_and_iff.1 h1
      exact ⟨u, hl, ((compl16_iff hD).1 hc).2⟩
    | false =>
      obtain ⟨u, hl, _, hAu⟩ := recFalse_false hA hr
      exact ⟨u, hl, not_of_sub hDA hAu⟩
  · intro h p hp
    rw [tb_eq]
    cases hst : st.testBit p with
    | false => simp only [cond_f]
    | true =>
      simp only [cond_t]
      cases hr : recFalse st e A p with
      | false => simp only [cond_f]
      | true =>
        simp only [cond_t]
        obtain ⟨u, hl, hDu⟩ := h p hp hst
        exact nz_and_iff.2 ⟨u, hl, (compl16_iff hD).2 ⟨libs_lt16 hp hl, hDu⟩⟩

theorem seedS_spec {st e A C occ p : Nat} :
    (seedS st e A C occ).testBit p = true ↔
      p < 16 ∧ C.testBit p = true ∧
        (tOf st e A p = true ∨ nz (sOf st e A p &&& (65535 ^^^ occ)) = true) := by
  unfold seedS
  simp only [rw_and, rw_xor]
  rw [testBit_orUpto]
  constructor
  · intro ⟨v, hv, h⟩
    rw [testBit_cond_zero, tb_eq] at h
    obtain ⟨hC, h⟩ := h
    cases ht : tOf st e A v with
    | true =>
      rw [ht] at h
      simp only [cond_t] at h
      rw [testBit_bit] at h
      have hvp : v = p := by simpa using h
      rw [← hvp]
      exact ⟨hv, hC, Or.inl ht⟩
    | false =>
      rw [ht] at h
      simp only [cond_f] at h
      rw [testBit_cond_bit] at h
      obtain ⟨hn, hvp⟩ := h
      rw [← hvp]
      exact ⟨hv, hC, Or.inr hn⟩
  · intro ⟨hp, hC, h⟩
    refine ⟨p, hp, ?_⟩
    rw [testBit_cond_zero, tb_eq]
    refine ⟨hC, ?_⟩
    cases ht : tOf st e A p with
    | true =>
      simp only [cond_t]
      rw [testBit_bit]
      simp
    | false =>
      simp only [cond_f]
      rw [testBit_cond_bit]
      rcases h with h | h
      · rw [ht] at h; cases h
      · exact ⟨h, rfl⟩

theorem stepS_spec {st e A C X p : Nat} :
    (stepS st e A C X).testBit p = true ↔
      X.testBit p = true ∨ (p < 16 ∧ C.testBit p = true ∧ nz (sOf st e A p &&& X) = true) := by
  unfold stepS
  simp only [rw_and, rw_or]
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_orUpto]
  constructor
  · intro h
    rcases h with h | ⟨v, hv, h⟩
    · exact Or.inl h
    · rw [testBit_cond_zero, tb_eq, testBit_cond_bit] at h
      obtain ⟨hC, hn, hvp⟩ := h
      rw [← hvp]
      exact Or.inr ⟨hv, hC, hn⟩
  · intro h
    rcases h with h | ⟨hp, hC, hn⟩
    · exact Or.inl h
    · refine Or.inr ⟨p, hp, ?_⟩
      rw [testBit_cond_zero, tb_eq, testBit_cond_bit]
      exact ⟨hC, hn, rfl⟩

/-! ### Closure -/

/-- The set of living stones: seven rounds of propagation from the seed. -/
def clo (st e A C D : Nat) : Nat := itn (stepS st e A C) 7 (seedS st e A C (C ||| D))

theorem seed_sub {st e A C occ : Nat} : Sub (seedS st e A C occ) C :=
  fun _ h => (seedS_spec.1 h).2.1

theorem step_infl {st e A C : Nat} (X : Nat) : Sub X (stepS st e A C X) :=
  fun _ h => stepS_spec.2 (Or.inl h)

theorem step_bd {st e A C X : Nat} (hX : Sub X C) : Sub (stepS st e A C X) C := by
  intro p h
  rcases stepS_spec.1 h with h | h
  · exact hX p h
  · exact h.2.1

theorem step_zero {st e A C : Nat} : stepS st e A C 0 = 0 := by
  apply Sub.antisymm
  · intro p h
    rcases stepS_spec.1 h with h | ⟨_, _, hn⟩
    · exact h
    · obtain ⟨s, _, hs⟩ := nz_and_iff.1 hn
      rw [Nat.zero_testBit] at hs
      cases hs
  · intro p h
    rw [Nat.zero_testBit] at h
    cases h

/-- The hypotheses of the static validity theorem for one colour.
    st: stones of that colour, e: vacant points, A: active points, C: new stones of that colour, D: new stones of the other colour, e': vacant points of the new board. -/
structure StatCtx (st e A C D e' : Nat) : Prop where
  hst : st < 65536
  hA : A < 65536
  hAe : Sub A e
  hC : Sub C A
  hD : Sub D A
  hCD : C &&& D = 0
  hcnt : cnt C 16 ≤ 8
  he' : ∀ s, e'.testBit s = (e.testBit s && !(C.testBit s || D.testBit s))

namespace StatCtx
variable {st e A C D e' : Nat}

theorem hClt (c : StatCtx st e A C D e') : C < 65536 := c.hC.lt c.hA
theorem hDlt (c : StatCtx st e A C D e') : D < 65536 := c.hD.lt c.hA
theorem hocc (c : StatCtx st e A C D e') : C ||| D < 65536 := or_lt c.hClt c.hDlt

theorem e'_of (c : StatCtx st e A C D e') {s : Nat} (he : e.testBit s = true)
    (hC : C.testBit s = false) (hD : D.testBit s = false) : e'.testBit s = true := by
  rw [c.he', he, hC, hD]; rfl

theorem e'_e (c : StatCtx st e A C D e') {s : Nat} (h : e'.testBit s = true) :
    e.testBit s = true ∧ C.testBit s = false ∧ D.testBit s = false := by
  rw [c.he'] at h
  cases h1 : e.testBit s <;> cases h2 : C.testBit s <;> cases h3 : D.testBit s <;> simp_all

theorem clo_fix (c : StatCtx st e A C D e') : stepS st e A C (clo st e A C D) = clo st e A C D :=
  itn_fix7 (stepS st e A C) C c.hClt step_infl (fun _ hx => step_bd hx) step_zero c.hcnt seed_sub

theorem clo_seed (_ : StatCtx st e A C D e') : Sub (seedS st e A C (C ||| D)) (clo st e A C D) :=
  itn_sub _ step_infl 7 _

theorem clo_sub (_ : StatCtx st e A C D e') : Sub (clo st e A C D) C :=
  itn_inv _ (fun X => Sub X C) (fun _ hx => step_bd hx) 7 _ seed_sub

/-- If the support set of a stone x of C contains a vacant point or a living stone u, then x lives too. -/
theorem clo_of_supp (c : StatCtx st e A C D e') {x u : Nat} (hx : x < 16) (hCx : C.testBit x = true)
    (hu : u < 16) (hsu : (supp st e x).testBit u = true)
    (h : e'.testBit u = true ∨ (clo st e A C D).testBit u = true) :
    (clo st e A C D).testBit x = true := by
  rcases h with h | h
  · apply c.clo_seed
    obtain ⟨he, hCu, hDu⟩ := c.e'_e h
    refine seedS_spec.2 ⟨hx, hCx, ?_⟩
    cases hAu : A.testBit u with
    | false => exact Or.inl ((tOf_iff c.hA).2 ⟨u, hu, hsu, he, hAu⟩)
    | true =>
      refine Or.inr (nz_and_iff.2 ⟨u, sOf_iff.2 ⟨hsu, hAu⟩, (compl16_iff c.hocc).2 ⟨hu, ?_⟩⟩)
      rw [Nat.testBit_or, hCu, hDu]; rfl
  · rw [← c.clo_fix]
    exact stepS_spec.2 (Or.inr ⟨hx, hCx, nz_and_iff.2 ⟨u, sOf_iff.2 ⟨hsu, c.hC u (c.clo_sub u h)⟩, h⟩⟩)

/-- A living stone belongs to a group with a liberty on the new board. -/
theorem clo_alive (c : StatCtx st e A C D e') :
    ∀ v, (clo st e A C D).testBit v = true → HasLibM (st ||| C) e' v := by
  have key : Sub (clo st e A C D) C ∧
      ∀ v, (clo st e A C D).testBit v = true → HasLibM (st ||| C) e' v := by
    unfold clo
    refine itn_inv (stepS st e A C)
      (fun X => Sub X C ∧ ∀ v, X.testBit v = true → HasLibM (st ||| C) e' v) ?_ 7 _ ?_
    · intro X ⟨hXC, hX⟩
      refine ⟨step_bd hXC, fun v hv => ?_⟩
      rcases stepS_spec.1 hv with hv | ⟨hv16, _, hn⟩
      · exact hX v hv
      · obtain ⟨s, hs1, hs2⟩ := nz_and_iff.1 hn
        obtain ⟨hsu, _⟩ := sOf_iff.1 hs1
        obtain ⟨q, hr, ha⟩ := supp_reach (C := C) hv16 hsu
        obtain ⟨t, x, hr2, ha2, hx⟩ := hX s hs2
        have hs' : (st ||| C).testBit s = true := sub_or_right st C s (hXC s hs2)
        exact ⟨t, x, (Reach.step hr ha hs').trans hr2, ha2, hx⟩
    · refine ⟨seed_sub, fun v hv => ?_⟩
      obtain ⟨hv16, _, h⟩ := seedS_spec.1 hv
      rcases h with h | h
      · obtain ⟨s, _, hsu, he, hAs⟩ := (tOf_iff c.hA).1 h
        obtain ⟨q, hr, ha⟩ := supp_reach (C := C) hv16 hsu
        exact ⟨q, s, hr, ha, c.e'_of he (not_of_sub c.hC hAs) (not_of_sub c.hD hAs)⟩
      · obtain ⟨s, hs1, hs2⟩ := nz_and_iff.1 h
        obtain ⟨hsu, hAs⟩ := sOf_iff.1 hs1
        obtain ⟨_, hocc⟩ := (compl16_iff c.hocc).1 hs2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hocc
        obtain ⟨q, hr, ha⟩ := supp_reach (C := C) hv16 hsu
        exact ⟨q, s, hr, ha, c.e'_of (c.hAe s hAs) hocc.1 hocc.2⟩
  exact key.2

/-- (V1) and (V2) imply that every group of this colour has a liberty on the new board. -/
theorem alive_of_static (c : StatCtx st e A C D e') (h1 : v1S st e A D = true)
    (h2 : clo st e A C D = C) : AliveM (st ||| C) e' := by
  have hCalive : ∀ u, C.testBit u = true → HasLibM (st ||| C) e' u :=
    fun u hu => c.clo_alive u (by rw [h2]; exact hu)
  rw [v1S_iff c.hA c.hDlt c.hD] at h1
  intro s hs
  rw [Nat.testBit_or, Bool.or_eq_true] at hs
  cases hCs : C.testBit s with
  | true => exact hCalive s hCs
  | false =>
    have hst : st.testBit s = true := by
      rcases hs with hs | hs
      · exact hs
      · rw [hCs] at hs; cases hs
    have hs16 : s < 16 := lt16_of_testBit c.hst hst
    obtain ⟨u, hlu, hDu⟩ := h1 s hs16 hst
    obtain ⟨heu, q, hr, ha⟩ := (libs_spec hs16).1 hlu
    have hr' : Reach (st ||| C) s q := hr.mono (sub_or_left st C)
    cases hCu : C.testBit u with
    | true =>
      obtain ⟨t, x, hr2, ha2, hx⟩ := hCalive u hCu
      exact ⟨t, x, (Reach.step hr' ha (sub_or_right st C u hCu)).trans hr2, ha2, hx⟩
    | false => exact ⟨q, u, hr', ha, c.e'_of heu hCu hDu⟩

/-- The point x of the new board is "supported": if x is a new stone it is a living stone, and if it is an old stone
    the liberties of its group contain a vacant point or a living stone. -/
def Good (st e A C D e' x : Nat) : Prop :=
  (C.testBit x = true → (clo st e A C D).testBit x = true) ∧
  (st.testBit x = true →
    ∃ u, (libs st e x).testBit u = true ∧ (e'.testBit u = true ∨ (clo st e A C D).testBit u = true))

theorem good_seed (c : StatCtx st e A C D e') {x s : Nat} (ha : AdjN x s) (hs : e'.testBit s = true) :
    Good st e A C D e' x := by
  have hx := ha.lt_left
  constructor
  · intro hCx
    exact c.clo_of_supp hx hCx ha.lt_right ((supp_spec hx).2 (Or.inl ha)) (Or.inl hs)
  · intro _
    exact ⟨s, (libs_spec hx).2 ⟨(c.e'_e hs).1, x, Reach.refl x, ha⟩, Or.inl hs⟩

theorem good_step (c : StatCtx st e A C D e') {x y : Nat} (hy' : (st ||| C).testBit y = true)
    (ha : AdjN x y) (hg : Good st e A C D e' y) : Good st e A C D e' x := by
  have hx := ha.lt_left
  have hy := ha.lt_right
  rw [Nat.testBit_or, Bool.or_eq_true] at hy'
  have hsty : C.testBit y = false → st.testBit y = true := by
    intro hCy
    rcases hy' with h | h
    · exact h
    · rw [hCy] at h; cases h
  constructor
  · intro hCx
    cases hCy : C.testBit y with
    | true =>
      exact c.clo_of_supp hx hCx hy ((supp_spec hx).2 (Or.inl ha)) (Or.inr (hg.1 hCy))
    | false =>
      obtain ⟨u, hlu, hu⟩ := hg.2 (hsty hCy)
      have hlx : (libs st e y).testBit x = true :=
        (libs_spec hy).2 ⟨c.hAe x (c.hC x hCx), y, Reach.refl y, ha.symm⟩
      exact c.clo_of_supp hx hCx (libs_lt16 hy hlu)
        ((supp_spec hx).2 (Or.inr ⟨y, hy, hsty hCy, hlx, hlu⟩)) hu
  · intro _
    cases hCy : C.testBit y with
    | true =>
      exact ⟨y, (libs_spec hx).2 ⟨c.hAe y (c.hC y hCy), x, Reach.refl x, ha⟩, Or.inr (hg.1 hCy)⟩
    | false =>
      obtain ⟨u, hlu, hu⟩ := hg.2 (hsty hCy)
      obtain ⟨heu, q, hrq, haq⟩ := (libs_spec hy).1 hlu
      exact ⟨u, (libs_spec hx).2 ⟨heu, q, Reach.head ha (hsty hCy) hrq, haq⟩, hu⟩

theorem good_path (c : StatCtx st e A C D e') {p t : Nat} (h : Reach (st ||| C) p t) :
    Good st e A C D e' t → Good st e A C D e' p := by
  induction h with
  | refl => exact fun hg => hg
  | @step q r h1 hadj hr ih => exact fun hg => ih (c.good_step hr hadj hg)

/-- If every group of this colour has a liberty on the new board, then (V1) and (V2) hold. -/
theorem static_of_alive (c : StatCtx st e A C D e') (h : AliveM (st ||| C) e') :
    v1S st e A D = true ∧ clo st e A C D = C := by
  constructor
  · rw [v1S_iff c.hA c.hDlt c.hD]
    intro p hp hst
    obtain ⟨t, x, hr, ha, hx⟩ := h p (sub_or_left st C p hst)
    obtain ⟨hex, _, hDx⟩ := c.e'_e hx
    have hnew : ∀ s, s < 16 → (st ||| C).testBit s = true → st.testBit s = false →
        C.testBit s = true := by
      intro s _ h1 h0
      rw [Nat.testBit_or, h0] at h1
      simpa using h1
    rcases reach_restrict hnew hr with hr' | ⟨q, u, hrq, haq, hCu⟩
    · exact ⟨x, (libs_spec hp).2 ⟨hex, t, hr', ha⟩, hDx⟩
    · exact ⟨u, (libs_spec hp).2 ⟨c.hAe u (c.hC u hCu), q, hrq, haq⟩, disj_bit c.hCD hCu⟩
  · apply Sub.antisymm c.clo_sub
    intro v hv
    obtain ⟨t, x, hr, ha, hx⟩ := h v (sub_or_right st C v hv)
    exact (c.good_path hr (c.good_seed ha hx)).1 hv

/-- The static validity theorem for one colour. -/
theorem vColS_iff (c : StatCtx st e A C D e') : vColS st e A C D = true ↔ AliveM (st ||| C) e' := by
  have hclo : itn (stepS st e A C) 7 (seedS st e A C (C ||| D)) = clo st e A C D := by unfold clo; rfl
  unfold vColS v2S
  rw [cond_and_iff, rw_or, beq_true_iff, hclo]
  exact ⟨fun ⟨h1, h2⟩ => c.alive_of_static h1 h2, c.static_of_alive⟩

end StatCtx

/-! ### The static validity theorem -/

/-- Static validity theorem (Theorem 2.7 of the paper): whether the board with disjoint additional stones (cb, cw) on active points is valid
    agrees with the scalar test validS. -/
theorem validS_eq {b w A cb cw : Nat} (hok : OkM b w) (hA : A < 65536) (hAe : Sub A (emp b w))
    (hcb : Sub cb A) (hcw : Sub cw A) (hd : cb &&& cw = 0) (h8 : cnt A 16 ≤ 8) :
    validS b w A cb cw = valid (b ||| cb) (w ||| cw) := by
  have hok' := okM_ext hok hA hAe hcb hcw hd
  have hd' : cw &&& cb = 0 := by rw [Nat.and_comm]; exact hd
  have cB : StatCtx b (emp b w) A cb cw (emp (b ||| cb) (w ||| cw)) :=
    { hst := hok.hb, hA := hA, hAe := hAe, hC := hcb, hD := hcw, hCD := hd,
      hcnt := Nat.le_trans (cnt_mono hcb 16) h8,
      he' := fun s => by
        rw [testBit_emp hok', testBit_emp hok, Nat.testBit_or, Nat.testBit_or]
        generalize decide (s < 16) = d
        cases d <;> cases b.testBit s <;> cases w.testBit s <;> cases cb.testBit s <;>
          cases cw.testBit s <;> rfl }
  have cW : StatCtx w (emp b w) A cw cb (emp (b ||| cb) (w ||| cw)) :=
    { hst := hok.hw, hA := hA, hAe := hAe, hC := hcw, hD := hcb, hCD := hd',
      hcnt := Nat.le_trans (cnt_mono hcw 16) h8,
      he' := fun s => by
        rw [testBit_emp hok', testBit_emp hok, Nat.testBit_or, Nat.testBit_or]
        generalize decide (s < 16) = d
        cases d <;> cases b.testBit s <;> cases w.testBit s <;> cases cb.testBit s <;>
          cases cw.testBit s <;> rfl }
  apply bool_ext
  unfold validS
  rw [emp_raw, cond_and_iff, cB.vColS_iff, cW.vColS_iff, valid_iff_alive hok']

end NoGo4
