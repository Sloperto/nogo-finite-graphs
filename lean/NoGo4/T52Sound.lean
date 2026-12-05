/-
NoGo4.T52Sound -- soundness of the T5.2 evaluator.

  t52MirrorWins_sound : t52MirrorWins b w = true → Loses (toBoard b w) Color.black

For every state of the mirror reachable set and every legal Black move q, the evaluator checks directly that White's mirror
reply 15 - q is legal.  The soundness proof therefore needs neither the mirror lemma (T5.1) nor the theory of mirror ataris:
"wherever Black plays, White can answer by mirroring, and the state after that has passed the check again" is unfolded by induction on the layers.
-/
import NoGo4.T52
import NoGo4.Symmetry
namespace NoGo4

theorem raw_sub (a b : Nat) : Nat.sub a b = a - b := rfl

/-! ### rev16 -/

theorem flipH_lt (x : Nat) : flipH x < 65536 := by
  unfold flipH
  simp only [raw_and, raw_or, raw_shl, raw_shr]
  have h1 : (x &&& 0x1111) <<< 3 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x1111; omega
  have h2 : (x &&& 0x2222) <<< 1 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x2222; omega
  exact or_lt (or_lt h1 h2) (or_lt (and_lt_right _ (by decide)) (and_lt_right _ (by decide)))

theorem testBit_rev16 (x i : Nat) (hi : i < 16) : (rev16 x).testBit i = x.testBit (15 - i) := by
  unfold rev16
  have h1 : fhN i < 16 := by unfold fhN; omega
  rw [testBit_flipH _ _ hi, testBit_flipV _ _ h1]
  have : fvN (fhN i) = 15 - i := by unfold fvN fhN; omega
  rw [this]

theorem rev16_lt (x : Nat) : rev16 x < 65536 := flipH_lt _

theorem rev16_or_bit (x : Nat) {p : Nat} (hp : p < 16) : rev16 (x ||| bit p) = rev16 x ||| bit (15 - p) := by
  apply eq_of_testBit16 (rev16_lt _) (or_lt (rev16_lt _) (bit_lt (by omega)))
  intro i hi
  rw [testBit_rev16 _ _ hi, Nat.testBit_or, Nat.testBit_or, testBit_rev16 _ _ hi, testBit_bit, testBit_bit]
  have : (p = 15 - i) ↔ (15 - p = i) := by omega
  simp [this]

/-! ### Failure marker (arbitrary fl) -/

theorem fail_or {fl x y : Nat} (h : x ||| y < fl) : x < fl ∧ y < fl :=
  ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

/-! ### Expansion -/

theorem expandState_spec (fl b : Nat) : ∀ k, expandState fl b k < fl → ∀ q, q < k →
    (b ||| rev16 b).testBit q = false → valid (b ||| bit q) (rev16 b) = true →
    valid (b ||| bit q) (rev16 b ||| bit (15 - q)) = true ∧ (expandState fl b k).testBit (b ||| bit q) = true
  | 0, _, q, hq, _, _ => absurd hq (Nat.not_lt_zero q)
  | k+1, hlt, q, hq, hemp, hval => by
    unfold expandState at hlt ⊢
    simp only [raw_and, raw_or, raw_sub] at hlt ⊢
    rw [nz_and_bit] at hlt ⊢
    cases h1 : (b ||| rev16 b).testBit k with
    | true =>
      simp only [h1, cond_t] at hlt ⊢
      have hqk : q ≠ k := fun e => by subst e; rw [h1] at hemp; cases hemp
      exact expandState_spec fl b k hlt q (by omega) hemp hval
    | false =>
      simp only [h1, cond_f] at hlt ⊢
      cases h2 : valid (b ||| bit k) (rev16 b) with
      | false =>
        simp only [h2, cond_f] at hlt ⊢
        have hqk : q ≠ k := fun e => by subst e; rw [h2] at hval; cases hval
        exact expandState_spec fl b k hlt q (by omega) hemp hval
      | true =>
        simp only [h2, cond_t] at hlt ⊢
        cases h3 : isMA b k with
        | true =>
          simp only [h3, cond_t] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        | false =>
          simp only [h3, cond_f] at hlt ⊢
          cases h4 : valid (b ||| bit k) (rev16 b ||| bit (15 - k)) with
          | false =>
            simp only [h4, cond_f] at hlt
            exact absurd hlt (Nat.lt_irrefl _)
          | true =>
            simp only [h4, cond_t] at hlt ⊢
            have hl := (fail_or hlt).1
            by_cases hqk : q = k
            · subst hqk
              exact ⟨h4, by simp [testBit_bit]⟩
            · obtain ⟨hv, hb⟩ := expandState_spec fl b k hl q (by omega) hemp hval
              exact ⟨hv, by simp [hb]⟩

theorem expandAll_spec (fl : Nat) : ∀ f F, expandAll fl f F < fl → ∀ s, F.testBit s = true →
    expandState fl s 16 < fl ∧ Sub (expandState fl s 16) (expandAll fl f F)
  | 0, F, hlt, s, hs => by
    unfold expandAll at hlt
    by_cases hF : F = 0
    · subst hF; simp at hs
    · rw [beq_false_iff.2 hF] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
  | f+1, F, hlt, s, hs => by
    unfold expandAll at hlt ⊢
    by_cases hF : F = 0
    · subst hF; simp at hs
    · rw [beq_false_iff.2 hF] at hlt ⊢
      simp only [cond_f, raw_or, raw_xor] at hlt ⊢
      obtain ⟨hl, hr⟩ := fail_or hlt
      by_cases hsh : s = hiBit F 16 0
      · subst hsh
        exact ⟨hl, sub_or_left _ _⟩
      · have hs' : (F ^^^ bit (hiBit F 16 0)).testBit s = true := by
          rw [Nat.testBit_xor, testBit_bit, hs]
          simp [Ne.symm hsh]
        obtain ⟨h1, h2⟩ := expandAll_spec fl f _ hr s hs'
        exact ⟨h1, h2.trans (sub_or_right _ _)⟩

/-! ### Induction on the layers -/

theorem mirrorLevels_sound (fl n : Nat) : ∀ f F, mirrorLevels fl n f F = true → ∀ s, F.testBit s = true → OkM s (rev16 s) →
    Loses (toBoard s (rev16 s)) Color.black
  | 0, F, h, s, hs, _ => by
    unfold mirrorLevels at h
    rw [beq_true_iff] at h
    subst h; simp at hs
  | f+1, F, h, s, hs, hok => by
    unfold mirrorLevels at h
    have hF : F ≠ 0 := by intro e; subst e; simp at hs
    rw [beq_false_iff.2 hF] at h
    simp only [cond_f] at h
    cases hble : Nat.ble fl (expandAll fl n F) with
    | true => rw [hble] at h; cases h
    | false =>
      rw [hble] at h
      simp only [cond_f] at h
      have hlt : expandAll fl n F < fl := by
        rw [ble_eq_decide] at hble
        have : ¬ fl ≤ expandAll fl n F := by simpa using hble
        omega
      obtain ⟨hst, hsub⟩ := expandAll_spec fl n F hlt s hs
      refine Loses.intro (fun p hleg => ?_)
      -- a legal Black move p
      have hla := (legalAt_iff hok true p).2 hleg
      rw [legalAt_eq, Bool.and_eq_true] at hla
      obtain ⟨hemp, hval⟩ := hla
      have hemp : (s ||| rev16 s).testBit p.val = false := by simpa using hemp
      have hval : valid (s ||| bit p.val) (rev16 s) = true := hval
      obtain ⟨hval2, hchild⟩ := expandState_spec fl s 16 hst p.val p.isLt hemp hval
      have hsp : s.testBit p.val = false ∧ (rev16 s).testBit p.val = false := by
        rw [Nat.testBit_or] at hemp
        cases h1 : s.testBit p.val <;> cases h2 : (rev16 s).testBit p.val <;> simp_all
      -- the board after the Black move
      have hok1 : OkM (s ||| bit p.val) (rev16 s) := hok.put_black p.isLt hsp.2
      have hB1 : place (toBoard s (rev16 s)) Color.black p = toBoard (s ||| bit p.val) (rev16 s) :=
        (toBoard_put_black s (rev16 s) p).symm
      rw [show (Color.black).opp = Color.white from rfl, hB1]
      -- White's mirror reply p' = 15 - p
      have hp' : 15 - p.val < 16 := by omega
      let p' : Pt := ⟨15 - p.val, hp'⟩
      have h15 : 15 - (15 - p.val) = p.val := by have := p.isLt; omega
      have hs' : s.testBit (15 - p.val) = false := by
        have := testBit_rev16 s p.val p.isLt
        rw [hsp.2] at this
        exact this.symm
      have hr' : (rev16 s).testBit (15 - p.val) = false := by
        rw [testBit_rev16 s _ hp', h15]; exact hsp.1
      have hne : p.val ≠ 15 - p.val := by have := p.isLt; omega
      have hemp1 : ((s ||| bit p.val) ||| rev16 s).testBit p'.val = false := by
        show ((s ||| bit p.val) ||| rev16 s).testBit (15 - p.val) = false
        rw [Nat.testBit_or, Nat.testBit_or, testBit_bit, hs', hr']
        simp [hne]
      have hleg' : Legal (toBoard (s ||| bit p.val) (rev16 s)) Color.white p' := by
        apply (legalAt_iff hok1 false p').1
        rw [legalAt_eq, hemp1]
        exact hval2
      refine Wins.intro p' hleg' ?_
      have hB2 : place (toBoard (s ||| bit p.val) (rev16 s)) Color.white p'
          = toBoard (s ||| bit p.val) (rev16 (s ||| bit p.val)) := by
        rw [rev16_or_bit s p.isLt]
        refine (toBoard_put_white (w := rev16 s) (p := p') ?_).symm
        show (s ||| bit p.val).testBit (15 - p.val) = false
        rw [Nat.testBit_or, testBit_bit, hs']
        simp [hne]
      rw [show (Color.white).opp = Color.black from rfl, hB2]
      have hok2 : OkM (s ||| bit p.val) (rev16 (s ||| bit p.val)) := by
        rw [rev16_or_bit s p.isLt]
        refine hok1.put_white hp' ?_
        rw [Nat.testBit_or, testBit_bit, hs']
        simp [hne]
      exact mirrorLevels_sound fl n f _ h _ (hsub _ hchild) hok2

theorem cond_false_split {c x : Bool} (h : (bif c then x else false) = true) : c = true ∧ x = true := by
  cases c <;> cases x <;> simp_all

/-- Soundness of T5.2: if the evaluator is true, then on the board (b, w) with Black to move, Black loses (White wins). -/
theorem t52MirrorWins_sound {b w : Nat} (h : t52MirrorWins b w = true) : Loses (toBoard b w) Color.black := by
  unfold t52MirrorWins at h
  obtain ⟨hok, h1⟩ := cond_false_split h
  obtain ⟨hrev, h2⟩ := cond_false_split h1
  have hw : rev16 b = w := beq_true_iff.1 hrev
  subst hw
  exact mirrorLevels_sound FAIL 2048 9 (bit b) h2 b (by simp [testBit_bit]) (okBoard_iff.1 hok).1

end NoGo4
