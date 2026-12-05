/-
NoGo4.T6Game -- soundness of the scalar T6 (second part of step 1 of T6).

On a valid board with at most 8 active points every later legal move is an active point (legal_persist),
and the validity of a board with additional stones is decided exactly by validS (validS_eq).  Hence the minimax
loseS on the active points agrees with Wins / Loses of the specification:

  t6MoverLosesS_sound : okBoard b w → t6MoverLosesS b w blk = true → Loses (toBoard b w) (col blk)
  t6MoverWinsS_sound  : okBoard b w → t6MoverWinsS b w blk = true  → Wins  (toBoard b w) (col blk)
-/
import NoGo4.T6Static
namespace NoGo4

theorem col_not (blk : Bool) : col (!blk) = (col blk).opp := by cases blk <;> rfl

theorem sub_or_bit {x A p : Nat} (hx : Sub x A) (hp : A.testBit p = true) : Sub (x ||| bit p) A := by
  intro i hi
  rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact hx i hi
  · have hpi : p = i := by simpa using hi
    rw [← hpi]; exact hp

theorem sub_or {x y A : Nat} (hx : Sub x A) (hy : Sub y A) : Sub (x ||| y) A := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact hx i hi
  · exact hy i hi

theorem free_of_empty {b w cb cw q : Nat} (h : ((b ||| cb) ||| (w ||| cw)).testBit q = false) :
    (cb ||| cw).testBit q = false := by
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or] at h
  rw [Nat.testBit_or]
  cases hb : b.testBit q <;> cases hc : cb.testBit q <;> cases hw : w.testBit q <;>
    cases hd : cw.testBit q <;> simp_all

theorem empty_of_free {b w cb cw p : Nat} (hb : b.testBit p = false) (hw : w.testBit p = false)
    (h : (cb ||| cw).testBit p = false) : ((b ||| cb) ||| (w ||| cw)).testBit p = false := by
  rw [Nat.testBit_or] at h
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hb, hw]
  cases hc : cb.testBit p <;> cases hd : cw.testBit p <;> simp_all

/-! ### Placing one more stone on a pattern -/

/-- Invariant of a pattern: it lies on the active points and its two parts are disjoint. -/
structure PatInv (A cb cw : Nat) : Prop where
  hcb : Sub cb A
  hcw : Sub cw A
  hd : cb &&& cw = 0

theorem PatInv.put {A cb cw : Nat} (h : PatInv A cb cw) (blk : Bool) {p : Nat}
    (hA : A.testBit p = true) (hfree : (cb ||| cw).testBit p = false) :
    PatInv A (putM cb cw blk p).1 (putM cb cw blk p).2 := by
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hfree
  cases blk
  · refine ⟨h.hcb, sub_or_bit h.hcw hA, and_eq_zero_of (fun i hi => ?_)⟩
    have hi' : cb.testBit i = true := hi
    show (cw ||| bit p).testBit i = false
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_false_iff]
    refine ⟨disj_bit h.hd hi', ?_⟩
    have hne : ¬ p = i := fun e => by rw [← e, hfree.1] at hi'; cases hi'
    simp [hne]
  · refine ⟨sub_or_bit h.hcb hA, h.hcw, and_eq_zero_of (fun i hi => ?_)⟩
    have hi' : (cb ||| bit p).testBit i = true := hi
    rw [Nat.testBit_or, testBit_bit, Bool.or_eq_true] at hi'
    rcases hi' with hi' | hi'
    · exact disj_bit h.hd hi'
    · have hpi : p = i := by simpa using hi'
      rw [← hpi]; exact hfree.2

theorem cnt_put {cb cw : Nat} (blk : Bool) {p : Nat} (hp : p < 16)
    (hfree : (cb ||| cw).testBit p = false) :
    cnt ((putM cb cw blk p).1 ||| (putM cb cw blk p).2) 16 = cnt (cb ||| cw) 16 + 1 := by
  have h : (putM cb cw blk p).1 ||| (putM cb cw blk p).2 = (cb ||| cw) ||| bit p := by
    cases blk
    · exact (Nat.or_assoc cb cw (bit p)).symm
    · show (cb ||| bit p) ||| cw = (cb ||| cw) ||| bit p
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_or, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  rw [h, cnt_or_bit hfree 16]
  simp [hp]

theorem putM_ext (b w cb cw : Nat) (blk : Bool) (p : Nat) :
    (putM (b ||| cb) (w ||| cw) blk p).1 = b ||| (putM cb cw blk p).1 ∧
    (putM (b ||| cb) (w ||| cw) blk p).2 = w ||| (putM cb cw blk p).2 := by
  cases blk
  · exact ⟨rfl, Nat.or_assoc w cw (bit p)⟩
  · exact ⟨Nat.or_assoc b cb (bit p), rfl⟩

/-! ### Unfolding loseS -/

theorem loseS_zero (b w A : Nat) (blk : Bool) (cb cw : Nat) :
    loseS b w A 0 blk cb cw = validS b w A cb cw := by
  rw [loseS]

theorem loseS_child (b w A f : Nat) (blk : Bool) (cb cw p : Nat) :
    (bif blk then !(loseS b w A f false (cb ||| bit p) cw) else !(loseS b w A f true cb (cw ||| bit p)))
      = !(loseS b w A f (!blk) (putM cb cw blk p).1 (putM cb cw blk p).2) := by
  cases blk <;> rfl

theorem loseS_succ (b w A f : Nat) (blk : Bool) (cb cw : Nat) :
    loseS b w A (f+1) blk cb cw =
      (bif validS b w A cb cw then
        allUpto (fun p => bif tb A p then
            (bif tb (cb ||| cw) p then true
             else !(loseS b w A f (!blk) (putM cb cw blk p).1 (putM cb cw blk p).2)) else true) 16
       else false) := by
  rw [loseS]
  simp only [rw_or, loseS_child]

theorem loseS_valid {b w A f : Nat} {blk : Bool} {cb cw : Nat} (h : loseS b w A f blk cb cw = true) :
    validS b w A cb cw = true := by
  cases f with
  | zero => rw [loseS_zero] at h; exact h
  | succ f => rw [loseS_succ, cond_and_iff] at h; exact h.1

/-! ### Soundness of the minimax -/

/-- The hypotheses on the set A of active points. -/
structure ActCtx (b w A : Nat) : Prop where
  hok : OkM b w
  hA : A < 65536
  hAe : Sub A (emp b w)
  h8 : cnt A 16 ≤ 8
  hpers : ∀ (cb cw : Nat) (blk : Bool) (q : Nat), OkM (b ||| cb) (w ||| cw) → q < 16 →
      legalAt (b ||| cb) (w ||| cw) blk q = true → A.testBit q = true

/-- The rule for eight active vacancies (Theorem 3.14 of the paper): if loseS is true at the pattern (cb, cw) the side to move loses,
    and if the board is valid and loseS is false the side to move wins. -/
theorem loseS_sound {b w A : Nat} (c : ActCtx b w A) :
    ∀ (f : Nat) (blk : Bool) (cb cw : Nat), PatInv A cb cw → f + cnt (cb ||| cw) 16 = cnt A 16 →
      (loseS b w A f blk cb cw = true → Loses (toBoard (b ||| cb) (w ||| cw)) (col blk)) ∧
      (valid (b ||| cb) (w ||| cw) = true → loseS b w A f blk cb cw = false →
        Wins (toBoard (b ||| cb) (w ||| cw)) (col blk))
  | 0, blk, cb, cw, inv, hf => by
    have hok' := okM_ext c.hok c.hA c.hAe inv.hcb inv.hcw inv.hd
    have hV := validS_eq c.hok c.hA c.hAe inv.hcb inv.hcw inv.hd c.h8
    have hfull : cb ||| cw = A := by
      apply Decidable.by_contra
      intro hne
      have := cnt_lt_of_ne (sub_or inv.hcb inv.hcw) c.hA hne
      omega
    constructor
    · intro _
      refine Loses.intro (fun q hq => ?_)
      have hq' := (legalAt_iff hok' blk q).2 hq
      have hact : A.testBit q.val = true := c.hpers cb cw blk q.val hok' q.isLt hq'
      have hfree := free_of_empty (legalAt_empty hq')
      rw [hfull, hact] at hfree
      cases hfree
    · intro hv hl
      rw [loseS_zero, hV, hv] at hl
      cases hl
  | f+1, blk, cb, cw, inv, hf => by
    have hok' := okM_ext c.hok c.hA c.hAe inv.hcb inv.hcw inv.hd
    have hV := validS_eq c.hok c.hA c.hAe inv.hcb inv.hcw inv.hd c.h8
    have child : ∀ p, p < 16 → A.testBit p = true → (cb ||| cw).testBit p = false →
        PatInv A (putM cb cw blk p).1 (putM cb cw blk p).2 ∧
        f + cnt ((putM cb cw blk p).1 ||| (putM cb cw blk p).2) 16 = cnt A 16 :=
      fun p hp hA hfree => ⟨inv.put blk hA hfree, by rw [cnt_put blk hp hfree]; omega⟩
    constructor
    · intro hl
      rw [loseS_succ, cond_and_iff, allUpto_iff] at hl
      refine Loses.intro (fun q hq => ?_)
      have hq' := (legalAt_iff hok' blk q).2 hq
      have hact : A.testBit q.val = true := c.hpers cb cw blk q.val hok' q.isLt hq'
      have hemp := legalAt_empty hq'
      have hfree := free_of_empty hemp
      obtain ⟨cinv, cf⟩ := child q.val q.isLt hact hfree
      have hg := hl.2 q.val q.isLt
      rw [tb_eq A q.val, hact, cond_t, tb_eq (cb ||| cw) q.val, hfree, cond_f] at hg
      have hlf : loseS b w A f (!blk) (putM cb cw blk q.val).1 (putM cb cw blk q.val).2 = false := by
        simpa using hg
      have hvalc : valid (b ||| (putM cb cw blk q.val).1) (w ||| (putM cb cw blk q.val).2) = true := by
        have h1 := legalAt_valid hq'
        rw [(putM_ext b w cb cw blk q.val).1, (putM_ext b w cb cw blk q.val).2] at h1
        exact h1
      have hw := (loseS_sound c f (!blk) _ _ cinv cf).2 hvalc hlf
      rw [col_not, ← (putM_ext b w cb cw blk q.val).1, ← (putM_ext b w cb cw blk q.val).2,
        toBoard_put blk hemp] at hw
      exact hw
    · intro hv hl
      rw [loseS_succ, hV, hv, cond_t] at hl
      obtain ⟨p, hp, hg⟩ := (allUpto_false_iff _ 16).1 hl
      cases hAp : A.testBit p with
      | false => rw [tb_eq A p, hAp, cond_f] at hg; cases hg
      | true =>
        rw [tb_eq A p, hAp, cond_t] at hg
        cases hfree : (cb ||| cw).testBit p with
        | true => rw [tb_eq (cb ||| cw) p, hfree, cond_t] at hg; cases hg
        | false =>
          rw [tb_eq (cb ||| cw) p, hfree, cond_f] at hg
          have hlt : loseS b w A f (!blk) (putM cb cw blk p).1 (putM cb cw blk p).2 = true := by
            simpa using hg
          obtain ⟨cinv, cf⟩ := child p hp hAp hfree
          have ih := (loseS_sound c f (!blk) _ _ cinv cf).1 hlt
          have hbe := emp_spec c.hok (c.hAe p hAp)
          have hemp := empty_of_free hbe.2.1 hbe.2.2 hfree
          have hvc : valid (b ||| (putM cb cw blk p).1) (w ||| (putM cb cw blk p).2) = true := by
            rw [← validS_eq c.hok c.hA c.hAe cinv.hcb cinv.hcw cinv.hd c.h8]
            exact loseS_valid hlt
          have hleg : legalAt (b ||| cb) (w ||| cw) blk p = true := by
            rw [legalAt_eq, hemp, (putM_ext b w cb cw blk p).1, (putM_ext b w cb cw blk p).2, hvc]
            rfl
          refine Wins.intro ⟨p, hp⟩ ((legalAt_iff hok' blk ⟨p, hp⟩).1 hleg) ?_
          rw [col_not, ← (putM_ext b w cb cw blk p).1, ← (putM_ext b w cb cw blk p).2,
            toBoard_put (p := ⟨p, hp⟩) blk hemp] at ih
          exact ih

/-! ### Soundness of the scalar T6 -/

theorem actCtx_active {b w : Nat} (hok : OkM b w) (h8 : cnt (activeMask b w) 16 ≤ 8) :
    ActCtx b w (activeMask b w) :=
  { hok := hok, hA := active_lt b w, hAe := active_sub_emp hok, h8 := h8,
    hpers := fun _ _ _ _ hok' hq h => legal_persist hok' hq h }

theorem patInv_zero (A : Nat) : PatInv A 0 0 :=
  ⟨fun i h => (by rw [Nat.zero_testBit] at h; cases h),
   fun i h => (by rw [Nat.zero_testBit] at h; cases h), (by decide)⟩

theorem cnt_zero_or : cnt (0 ||| 0) 16 = 0 := by decide

/-- Soundness of the scalar T6 (mover loses). -/
theorem t6MoverLosesS_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverLosesS b w blk = true) : Loses (toBoard b w) (col blk) := by
  obtain ⟨hokM, _⟩ := okBoard_iff.1 hok
  unfold t6MoverLosesS at h
  rw [cond_and_iff] at h
  have h8 : cnt (activeMask b w) 16 ≤ 8 := Nat.le_of_ble_eq_true h.1
  have hf : cnt (activeMask b w) 16 + cnt (0 ||| 0) 16 = cnt (activeMask b w) 16 := by
    rw [cnt_zero_or]; rfl
  have key := (loseS_sound (actCtx_active hokM h8) _ blk 0 0 (patInv_zero _) hf).1 h.2
  rw [Nat.or_zero, Nat.or_zero] at key
  exact key

/-- Soundness of the scalar T6 (mover wins). -/
theorem t6MoverWinsS_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverWinsS b w blk = true) : Wins (toBoard b w) (col blk) := by
  obtain ⟨hokM, hval⟩ := okBoard_iff.1 hok
  unfold t6MoverWinsS at h
  rw [cond_and_iff] at h
  have h8 : cnt (activeMask b w) 16 ≤ 8 := Nat.le_of_ble_eq_true h.1
  have hf : cnt (activeMask b w) 16 + cnt (0 ||| 0) 16 = cnt (activeMask b w) 16 := by
    rw [cnt_zero_or]; rfl
  have hl : loseS b w (activeMask b w) (cnt (activeMask b w) 16) blk 0 0 = false := by
    simpa using h.2
  have hv : valid (b ||| 0) (w ||| 0) = true := by
    rw [Nat.or_zero, Nat.or_zero]; exact hval
  have key := (loseS_sound (actCtx_active hokM h8) _ blk 0 0 (patInv_zero _) hf).2 hv hl
  rw [Nat.or_zero, Nat.or_zero] at key
  exact key

end NoGo4
