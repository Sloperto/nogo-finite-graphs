/-
NoGo4.StrongSound -- the general theorem of the strong solution: completeness of the reachable set and soundness of the values.

If the look-up functions lk (entry table) and lf (table of T6 terminals) satisfy the certification condition Cert, then
StrongValueCorrect (evalBoardWith lk) holds.  The contents of the tables do not occur in this file (they are parameters).

  Cert N lk lf    : the certification condition.  Every part has the form "for each item of a table one kernel computation is true".
                    (Everything except root is ValCert.)
      top         : the table is empty for rank >= N.
      root        : the empty board is in the table.
      entry       : every entry of the table passes entryCheck (value certification + closure of the reachable set).
      leaf        : every item of the terminal table passes leafCheck (T6 evaluation).
  reach_covered   : completeness.  A reachable position has |A| <= 8 or is in the table (induction on Reachable).
  table_value     : soundness of the values.  A table value is the true outcome (from high rank down, induction on N - rank).
  strong_sound    : Cert N lk lf → StrongValueCorrect (evalBoardWith lk)
  move_label      : StrongValueCorrect gives the label of every legal move of every reachable position.
-/
import NoGo4.StrongSpec
import NoGo4.StrongTable
namespace NoGo4

/-- Value certification condition (without the empty board).  lk r k : entry table of rank r, lf r k : table of T6 terminals with r stones. -/
structure ValCert (N : Nat) (lk lf : Nat → Nat → Option Nat) : Prop where
  top : ∀ r k, N ≤ r → lk r k = none
  entry : ∀ r k v, lk r k = some v → entryCheck r (lk (r+1)) (lf (r+1)) k v = true
  leaf : ∀ r k x, lf r k = some x → leafCheck k x = true

/-- Certification condition: the value certification condition and, in addition, the empty board is in the table. -/
structure Cert (N : Nat) (lk lf : Nat → Nat → Option Nat) : Prop extends ValCert N lk lf where
  root : (lk 0 (canonKey 0 0 true)).isSome = true

/-- The pair of masks represents a valid board. -/
structure Pos (b w : Nat) : Prop where
  ok : OkM b w
  val : Valid (toBoard b w)

theorem Pos.map {b w : Nat} (h : Pos b w) {k : Nat} (hk : k < 8) : Pos (img k b) (img k w) :=
  ⟨h.ok.img hk, (valid_img hk).2 h.val⟩

theorem pos_empty : Pos 0 0 :=
  ⟨⟨by decide, by decide, by decide⟩, by rw [← emptyBoard_eq]; exact fun p hp => absurd rfl hp⟩

/-- The pair of masks after one legal move. -/
theorem Pos.child {b w : Nat} (h : Pos b w) (blk : Bool) (p : Pt) (hl : legalAt b w blk p.val = true) :
    Pos (putM b w blk p.val).1 (putM b w blk p.val).2 ∧
    toBoard (putM b w blk p.val).1 (putM b w blk p.val).2 = place (toBoard b w) (col blk) p ∧
    Legal (toBoard b w) (col blk) p := by
  have he := legalAt_empty hl
  have hL := (legalAt_iff h.ok blk p).1 hl
  have hB := toBoard_put blk he
  exact ⟨⟨h.ok.put blk p.isLt he, by rw [hB]; exact hL.2⟩, hB, hL⟩

/-- The canonical key is the key of one of the eight images, and the masks and the side to move of that image can be recovered from it. -/
theorem Pos.canon {b w : Nat} (h : Pos b w) (blk : Bool) :
    ∃ k, k < 8 ∧ kb (canonKey b w blk) = img k b ∧ kw (canonKey b w blk) = img k w ∧
      kblk (canonKey b w blk) = blk := by
  obtain ⟨k, hk, e⟩ := canon_mem b w blk
  have hb := img_lt hk h.ok.hb
  have hw := img_lt hk h.ok.hw
  exact ⟨k, hk, by rw [e]; exact kb_key blk hb, by rw [e]; exact kw_key blk hb hw,
    by rw [e]; exact kblk_key blk hb hw⟩

theorem childVal_some {lk lf : Nat → Option Nat} {ck x : Nat} (h : childVal lk lf ck = some x) :
    lf ck = some x ∨ lk ck = some x := by
  unfold childVal at h
  cases hf : lf ck with
  | some y => rw [hf] at h; exact Or.inl h
  | none => rw [hf] at h; exact Or.inr h

/-! ### Terminals -/

/-- A position in the terminal table: it has at most 8 active points and the table value is the true outcome. -/
theorem leaf_value {N : Nat} {lk lf : Nat → Nat → Option Nat} (C : ValCert N lk lf) {b w : Nat} (h : Pos b w)
    {blk : Bool} {r x : Nat} (hx : lf r (canonKey b w blk) = some x) :
    small b w = true ∧ (x = 0 → Loses (toBoard b w) (col blk)) ∧ (x ≠ 0 → Wins (toBoard b w) (col blk)) := by
  obtain ⟨k, hk, e1, e2, e3⟩ := h.canon blk
  have hc := C.leaf r _ x hx
  unfold leafCheck at hc
  rw [e1, e2, e3] at hc
  have hP := h.map hk
  cases h0 : Nat.beq x 0 with
  | true =>
    rw [h0, cond_t] at hc
    have hx0 : x = 0 := beq_true_iff.1 h0
    refine ⟨?_, fun _ => ?_, fun hne => absurd hx0 hne⟩
    · rw [← small_img h.ok hk]; exact small_of_t6Loses hc
    · exact (loses_img hk _).1 (t6MoverLoses_sound' hP.ok hP.val hc)
  | false =>
    rw [h0, cond_f] at hc
    have hx0 : x ≠ 0 := beq_false_iff.1 h0
    refine ⟨?_, fun e => absurd e hx0, fun _ => ?_⟩
    · rw [← small_img h.ok hk]; exact small_of_t6Wins hc
    · exact (wins_img hk _).1 (t6MoverWins_sound' hP.ok hP.val hc)

/-! ### What the entry check says -/

/-- Value certification: if the values of the children are correct (hc), so is the value of an entry that passes the check. -/
theorem entryM_value {r : Nat} {lk lf : Nat → Option Nat} {b w : Nat} {blk : Bool} {v : Nat} (h : Pos b w)
    (hc : ∀ (p : Pt) (x : Nat), legalAt b w blk p.val = true →
        childVal lk lf (childKey b w blk p.val) = some x →
        (x = 0 → Loses (place (toBoard b w) (col blk) p) (col blk).opp) ∧
        (x ≠ 0 → Wins (place (toBoard b w) (col blk) p) (col blk).opp))
    (he : entryCheckM r lk lf b w blk v = true) :
    (v = 0 → Loses (toBoard b w) (col blk)) ∧ (v ≠ 0 → Wins (toBoard b w) (col blk)) := by
  unfold entryCheckM at he
  cases h0 : Nat.beq v 0 with
  | true =>
    rw [h0, cond_t] at he
    have hv : v = 0 := beq_true_iff.1 h0
    refine ⟨fun _ => Loses.intro (fun p hleg => ?_), fun hne => absurd hv hne⟩
    have hl : legalAt b w blk p.val = true := (legalAt_iff h.ok blk p).2 hleg
    have hw := (allUpto_iff _ 16).1 he p.val p.isLt
    unfold winsAt at hw
    rw [hl, cond_t] at hw
    obtain ⟨x, hx, hne⟩ := optNz_iff.1 hw
    exact (hc p x hl hx).2 hne
  | false =>
    rw [h0, cond_f] at he
    have hv : v ≠ 0 := beq_false_iff.1 h0
    refine ⟨fun e => absurd e hv, fun _ => ?_⟩
    obtain ⟨h1, he⟩ := cond_false_split he
    obtain ⟨h2, he⟩ := cond_false_split he
    obtain ⟨h3, _⟩ := cond_false_split he
    have hlt : Nat.sub v 1 < 16 := by
      have : v ≤ 16 := Nat.le_of_ble_eq_true h1
      show v - 1 < 16; omega
    have hx := optZero_iff.1 h3
    exact Wins.intro ⟨Nat.sub v 1, hlt⟩ ((h.child blk ⟨_, hlt⟩ h2).2.2) ((hc ⟨_, hlt⟩ 0 h2 hx).1 rfl)

/-- Closure: a legal child of an entry that passes the check has rank 8 or more, or is in the table, or is in the terminal table,
    or has at most 8 active points. -/
theorem entryM_covered {r : Nat} {lk lf : Nat → Option Nat} {b w : Nat} {blk : Bool} {v : Nat}
    (he : entryCheckM r lk lf b w blk v = true) {q : Nat} (hq : q < 16) (hl : legalAt b w blk q = true) :
    7 ≤ r ∨ (lk (childKey b w blk q)).isSome = true ∨ (lf (childKey b w blk q)).isSome = true ∨
      childSmall b w blk q = true := by
  unfold entryCheckM at he
  cases h0 : Nat.beq v 0 with
  | true =>
    rw [h0, cond_t] at he
    have hw := (allUpto_iff _ 16).1 he q hq
    unfold winsAt at hw
    rw [hl, cond_t] at hw
    obtain ⟨x, hx, _⟩ := optNz_iff.1 hw
    rcases childVal_some hx with hf | hk
    · exact Or.inr (Or.inr (Or.inl (by rw [hf]; rfl)))
    · exact Or.inr (Or.inl (by rw [hk]; rfl))
  | false =>
    rw [h0, cond_f] at he
    obtain ⟨_, he⟩ := cond_false_split he
    obtain ⟨_, he⟩ := cond_false_split he
    obtain ⟨_, he⟩ := cond_false_split he
    cases h7 : Nat.ble 7 r with
    | true => exact Or.inl (Nat.le_of_ble_eq_true h7)
    | false =>
      rw [h7, cond_f] at he
      have hcv := (allUpto_iff _ 16).1 he q hq
      unfold coveredAt at hcv
      rw [hl, cond_t] at hcv
      cases h1 : (lk (childKey b w blk q)).isSome with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        rw [h1, cond_f] at hcv
        cases h2 : (lf (childKey b w blk q)).isSome with
        | true => exact Or.inr (Or.inr (Or.inl rfl))
        | false =>
          rw [h2, cond_f] at hcv
          exact Or.inr (Or.inr (Or.inr hcv))

/-! ### Soundness of the values -/

/-- A table value is the true outcome.  Induction on n = N - r: entries of high rank are correct first. -/
theorem table_value {N : Nat} {lk lf : Nat → Nat → Option Nat} (C : ValCert N lk lf) :
    ∀ n r, r + n = N → ∀ (b w : Nat) (blk : Bool) (v : Nat), Pos b w → lk r (canonKey b w blk) = some v →
      (v = 0 → Loses (toBoard b w) (col blk)) ∧ (v ≠ 0 → Wins (toBoard b w) (col blk))
  | 0, r, hr, b, w, blk, v, _, hv => by
    have := C.top r (canonKey b w blk) (by omega)
    rw [this] at hv; cases hv
  | n+1, r, hr, b, w, blk, v, h, hv => by
    obtain ⟨k, hk, e1, e2, e3⟩ := h.canon blk
    have he := C.entry r _ v hv
    unfold entryCheck at he
    rw [e1, e2, e3] at he
    have hT := h.map hk
    have horacle : ∀ (p : Pt) (x : Nat), legalAt (img k b) (img k w) blk p.val = true →
        childVal (lk (r+1)) (lf (r+1)) (childKey (img k b) (img k w) blk p.val) = some x →
        (x = 0 → Loses (place (toBoard (img k b) (img k w)) (col blk) p) (col blk).opp) ∧
        (x ≠ 0 → Wins (place (toBoard (img k b) (img k w)) (col blk) p) (col blk).opp) := by
      intro p x hl hx
      obtain ⟨hC, hB, _⟩ := hT.child blk p hl
      rw [childKey_eq] at hx
      rw [← hB, ← col_not]
      rcases childVal_some hx with hf | hk'
      · exact (leaf_value C hC hf).2
      · exact table_value C n (r+1) (by omega) _ _ _ x hC hk'
    have hval := entryM_value hT horacle he
    exact ⟨fun e => (loses_img hk _).1 (hval.1 e), fun e => (wins_img hk _).1 (hval.2 e)⟩

/-! ### Completeness of the reachable set -/

/-- A reachable position is written as a valid pair of masks, and it has at most 8 active points or is in the table. -/
theorem reach_covered {N : Nat} {lk lf : Nat → Nat → Option Nat} (C : Cert N lk lf) :
    ∀ {B : Board} {c : Color}, Reachable B c →
      ∃ b w, Pos b w ∧ B = toBoard b w ∧
        (small b w = true ∨ (lk (stones b w) (canonKey b w (isBlack c))).isSome = true) := by
  intro B c hR
  induction hR with
  | init =>
    refine ⟨0, 0, pos_empty, emptyBoard_eq, Or.inr ?_⟩
    have : stones 0 0 = 0 := by decide
    rw [this]; exact C.root
  | @step B c p hR hleg ih =>
    obtain ⟨b, w, hP, rfl, hcov⟩ := ih
    have hcol := col_isBlack c
    have hl : legalAt b w (isBlack c) p.val = true :=
      (legalAt_iff hP.ok (isBlack c) p).2 (by rw [hcol]; exact hleg)
    obtain ⟨hC, hB, _⟩ := hP.child (isBlack c) p hl
    have he := legalAt_empty hl
    refine ⟨_, _, hC, by rw [hB, hcol], ?_⟩
    rw [isBlack_opp]
    rcases hcov with hs | hin
    · exact Or.inl (small_put hP.ok _ p.isLt he hs)
    · cases hv : lk (stones b w) (canonKey b w (isBlack c)) with
      | none => rw [hv] at hin; cases hin
      | some v =>
        obtain ⟨k, hk, e1, e2, e3⟩ := hP.canon (isBlack c)
        have hE := C.entry _ _ v hv
        unfold entryCheck at hE
        rw [e1, e2, e3] at hE
        obtain ⟨σ, τ, hσ, _, hpull⟩ := toBoard_img hk
        have hT := hP.map hk
        -- In the entry T = img k (b, w) the same move is τ p.
        have hlT : legalAt (img k b) (img k w) (isBlack c) (τ p).val = true := by
          apply (legalAt_iff hT.ok _ _).2
          rw [hpull, legal_pull hσ, hσ.right, hcol]; exact hleg
        obtain ⟨hCT, hBT, _⟩ := hT.child (isBlack c) (τ p) hlT
        -- The child of T is the same image of the original child.
        have eimg := toBoard_inj hCT.ok (hC.ok.img hk)
          (by rw [hBT, hpull b w, place_pull hσ, hσ.right, hpull, hB])
        have eck : childKey (img k b) (img k w) (isBlack c) (τ p).val
            = canonKey (putM b w (isBlack c) p.val).1 (putM b w (isBlack c) p.val).2 (!isBlack c) := by
          rw [childKey_eq, eimg.1, eimg.2, canon_img hC.ok.hb hC.ok.hw _ hk]
        have hst := stones_put (isBlack c) p.isLt he
        rcases entryM_covered hE (τ p).isLt hlT with h7 | h1 | h2 | h3
        · exact Or.inl (small_of_stones hC.ok (by rw [hst]; omega))
        · exact Or.inr (by rw [hst, ← eck]; exact h1)
        · rw [eck] at h2
          cases hf : lf (stones b w + 1)
              (canonKey (putM b w (isBlack c) p.val).1 (putM b w (isBlack c) p.val).2 (!isBlack c)) with
          | none => rw [hf] at h2; cases h2
          | some x => exact Or.inl (leaf_value C.toValCert hC hf).1
        · rw [childSmall_eq, eimg.1, eimg.2, small_img hC.ok hk] at h3
          exact Or.inl h3

/-! ### Conclusion -/

theorem optNz_some (v : Nat) : optNz (some v) = nz v := rfl

/-- The general theorem of the strong solution: the value function built from a table satisfying the certification condition is correct at every reachable position. -/
theorem strong_sound {N : Nat} {lk lf : Nat → Nat → Option Nat} (C : Cert N lk lf) :
    StrongValueCorrect (evalBoardWith lk) := by
  intro B c hR
  obtain ⟨b, w, hP, rfl, hcov⟩ := reach_covered C hR
  rw [evalBoardWith_toBoard lk hP.ok c]
  unfold evalMask
  have hcol := col_isBlack c
  cases hs : small b w with
  | true =>
    rw [cond_t]
    constructor
    · intro h
      have hl : t6MoverLoses b w (isBlack c) = false := by simpa using h
      have := t6MoverWins_sound' hP.ok hP.val (t6_total hs hl)
      rwa [hcol] at this
    · intro h
      have hl : t6MoverLoses b w (isBlack c) = true := by simpa using h
      have := t6MoverLoses_sound' hP.ok hP.val hl
      rwa [hcol] at this
  | false =>
    rw [cond_f]
    rcases hcov with h1 | h1
    · rw [hs] at h1; cases h1
    · cases hv : lk (stones b w) (canonKey b w (isBlack c)) with
      | none => rw [hv] at h1; cases h1
      | some v =>
        have hN : stones b w < N := by
          apply Nat.lt_of_not_le
          intro hle
          have := C.top _ (canonKey b w (isBlack c)) hle
          rw [this] at hv; cases hv
        have hval := table_value C.toValCert (N - stones b w) (stones b w) (by omega) b w (isBlack c) v hP hv
        rw [hcol] at hval
        rw [optNz_some]
        constructor
        · intro h; exact hval.2 (nz_true_iff.1 h)
        · intro h
          apply hval.1
          cases v with
          | zero => rfl
          | succ m => rw [nz_eq] at h; simp at h

/-! ### Corollary: labels of legal moves -/

mutual
  theorem wins_not_loses : ∀ {B : Board} {c : Color}, Wins B c → Loses B c → False
    | _, _, Wins.intro p hleg hl, Loses.intro hall => loses_not_wins hl (hall p hleg)
  theorem loses_not_wins : ∀ {B : Board} {c : Color}, Loses B c → Wins B c → False
    | _, _, Loses.intro hall, Wins.intro p hleg hl => wins_not_loses (hall p hleg) hl
end

/-- At a reachable position, val is true iff the side to move wins. -/
theorem value_iff {val : Board → Color → Bool} (h : StrongValueCorrect val) {B : Board} {c : Color}
    (hR : Reachable B c) : val B c = true ↔ Wins B c := by
  refine ⟨(h B c hR).1, fun hw => ?_⟩
  cases hv : val B c with
  | true => rfl
  | false => exact (wins_not_loses hw ((h B c hR).2 hv)).elim

/-- Labels of legal moves: a legal move p of the reachable position (B, c) is a winning move (after it the opponent loses)
    iff val is false at the position after it. -/
theorem move_label {val : Board → Color → Bool} (h : StrongValueCorrect val) {B : Board} {c : Color} {p : Pt}
    (hR : Reachable B c) (hL : Legal B c p) :
    val (place B c p) c.opp = false ↔ Loses (place B c p) c.opp := by
  have hR' := Reachable.step hR hL
  refine ⟨(h _ _ hR').2, fun hl => ?_⟩
  cases hv : val (place B c p) c.opp with
  | false => rfl
  | true => exact (wins_not_loses ((h _ _ hR').1 hv) hl).elim

end NoGo4
