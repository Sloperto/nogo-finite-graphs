/-
NoGo4.Symmetry -- D8 invariance.

  1. Specification level: the pull-back pull σ B of a board along a grid automorphism σ preserves Valid, Legal, Wins, Loses.
  2. Mask level: flipV, flipH, transp are actions of grid automorphisms.
  3. d8_wins_iff: if d8Match b w b' w' = true, the two boards have the same outcome.
-/
import NoGo4.Bridge
namespace NoGo4

/-! ### Specification level -/

/-- σ is a grid automorphism and τ is its inverse. -/
structure GridAuto (σ τ : Pt → Pt) : Prop where
  left : ∀ p, τ (σ p) = p
  right : ∀ p, σ (τ p) = p
  adj : ∀ p q, Adj p q → Adj (σ p) (σ q)
  adj_inv : ∀ p q, Adj p q → Adj (τ p) (τ q)

theorem GridAuto.symm {σ τ : Pt → Pt} (h : GridAuto σ τ) : GridAuto τ σ :=
  ⟨h.right, h.left, h.adj_inv, h.adj⟩

theorem GridAuto.id : GridAuto (fun p => p) (fun p => p) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem GridAuto.comp {σ₁ τ₁ σ₂ τ₂ : Pt → Pt} (h₁ : GridAuto σ₁ τ₁) (h₂ : GridAuto σ₂ τ₂) :
    GridAuto (fun p => σ₁ (σ₂ p)) (fun p => τ₂ (τ₁ p)) :=
  ⟨fun p => by simp [h₁.left, h₂.left], fun p => by simp [h₁.right, h₂.right],
   fun p q h => h₁.adj _ _ (h₂.adj _ _ h), fun p q h => h₂.adj_inv _ _ (h₁.adj_inv _ _ h)⟩

/-- The pull-back of a board along σ: the point p of the new board gets the state of σ p in the old board. -/
def pull (σ : Pt → Pt) (B : Board) : Board := fun p => B (σ p)

theorem pull_pull_inv {σ τ : Pt → Pt} (h : GridAuto σ τ) (B : Board) : pull τ (pull σ B) = B := by
  funext p; simp [pull, h.right]

theorem conn_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} {p q : Pt} (hc : Conn (pull σ B) p q) :
    Conn B (σ p) (σ q) := by
  induction hc with
  | refl => exact Conn.refl _
  | step _ hadj hr ih => exact Conn.step ih (h.adj _ _ hadj) hr

theorem valid_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} (hv : Valid B) : Valid (pull σ B) := by
  intro p hp
  obtain ⟨q, r, hc, hadj, hr⟩ := hv (σ p) hp
  have hc' : Conn (pull τ (pull σ B)) (σ p) q := by rw [pull_pull_inv h]; exact hc
  have hc'' := conn_pull h.symm hc'
  rw [h.left] at hc''
  refine ⟨τ q, τ r, hc'', h.adj_inv _ _ hadj, ?_⟩
  simp [pull, h.right, hr]

theorem valid_pull_iff {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} : Valid (pull σ B) ↔ Valid B :=
  ⟨fun hv => by have := valid_pull h.symm hv; rwa [pull_pull_inv h] at this, valid_pull h⟩

theorem place_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) (B : Board) (c : Color) (p : Pt) :
    place (pull σ B) c p = pull σ (place B c (σ p)) := by
  funext q
  unfold place pull
  by_cases hq : q = p
  · subst hq; simp
  · have : σ q ≠ σ p := fun e => hq (by have := congrArg τ e; rwa [h.left, h.left] at this)
    simp [hq, this]

theorem legal_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} {c : Color} {p : Pt} :
    Legal (pull σ B) c p ↔ Legal B c (σ p) := by
  unfold Legal
  rw [place_pull h, valid_pull_iff h]
  rfl

mutual
  theorem wins_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) : ∀ {B : Board} {c : Color}, Wins B c → Wins (pull σ B) c
    | B, c, Wins.intro p hleg hl => by
      have hleg' : Legal (pull σ B) c (τ p) := (legal_pull h).2 (by rw [h.right]; exact hleg)
      refine Wins.intro (τ p) hleg' ?_
      rw [place_pull h, h.right]
      exact loses_pull h hl
  theorem loses_pull {σ τ : Pt → Pt} (h : GridAuto σ τ) : ∀ {B : Board} {c : Color}, Loses B c → Loses (pull σ B) c
    | B, c, Loses.intro hall => by
      refine Loses.intro (fun p hleg => ?_)
      rw [place_pull h]
      exact wins_pull h (hall (σ p) ((legal_pull h).1 hleg))
end

theorem wins_pull_iff {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} {c : Color} :
    Wins (pull σ B) c ↔ Wins B c :=
  ⟨fun hw => by have := wins_pull h.symm hw; rwa [pull_pull_inv h] at this, wins_pull h⟩

theorem loses_pull_iff {σ τ : Pt → Pt} (h : GridAuto σ τ) {B : Board} {c : Color} :
    Loses (pull σ B) c ↔ Loses B c :=
  ⟨fun hw => by have := loses_pull h.symm hw; rwa [pull_pull_inv h] at this, loses_pull h⟩

/-- The two boards are carried into each other by a grid automorphism. -/
def D8Rel (B B' : Board) : Prop := ∃ σ τ, GridAuto σ τ ∧ B' = pull σ B

theorem D8Rel.refl (B : Board) : D8Rel B B := ⟨_, _, GridAuto.id, rfl⟩

theorem D8Rel.step {σ τ : Pt → Pt} (h : GridAuto σ τ) {B B' : Board} (hr : D8Rel B B') : D8Rel B (pull σ B') := by
  obtain ⟨σ₁, τ₁, h₁, rfl⟩ := hr
  exact ⟨_, _, h₁.comp h, rfl⟩

theorem D8Rel.wins_iff {B B' : Board} (h : D8Rel B B') (c : Color) : Wins B c ↔ Wins B' c := by
  obtain ⟨σ, τ, hσ, rfl⟩ := h
  exact (wins_pull_iff hσ).symm

theorem D8Rel.loses_iff {B B' : Board} (h : D8Rel B B') (c : Color) : Loses B c ↔ Loses B' c := by
  obtain ⟨σ, τ, hσ, rfl⟩ := h
  exact (loses_pull_iff hσ).symm

/-! ### Mask level: maps of points -/

/-- The point map of the top-bottom reflection. -/
def fvN (i : Nat) : Nat := i + 12 - 8 * (i / 4)
/-- The point map of the left-right reflection. -/
def fhN (i : Nat) : Nat := i + 3 - 2 * (i % 4)
/-- The point map of the diagonal reflection. -/
def tpN (i : Nat) : Nat := 4 * (i % 4) + i / 4

theorem testBit_flipV (x i : Nat) (hi : i < 16) : (flipV x).testBit i = x.testBit (fvN i) := by
  unfold flipV
  simp only [raw_and, raw_or, raw_shl, raw_shr, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  rcases cases16 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fvN, litBit 15, litBit 240]

theorem testBit_flipH (x i : Nat) (hi : i < 16) : (flipH x).testBit i = x.testBit (fhN i) := by
  unfold flipH
  simp only [raw_and, raw_or, raw_shl, raw_shr, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  rcases cases16 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fhN, litBit 4369, litBit 8738]

theorem testBit_transp (x i : Nat) (hi : i < 16) : (transp x).testBit i = x.testBit (tpN i) := by
  unfold transp
  simp only [raw_and, raw_or, raw_shl, raw_shr, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  rcases cases16 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tpN, litBit 33825, litBit 2114, litBit 132, litBit 8]

/-- Top-bottom reflection (points). -/
def sV (p : Pt) : Pt := ⟨fvN p.val, by have := p.isLt; unfold fvN; omega⟩
/-- Left-right reflection (points). -/
def sH (p : Pt) : Pt := ⟨fhN p.val, by have := p.isLt; unfold fhN; omega⟩
/-- Diagonal reflection (points). -/
def sT (p : Pt) : Pt := ⟨tpN p.val, by have := p.isLt; unfold tpN; omega⟩

theorem autoV : GridAuto sV sV := by
  have inv : ∀ p, sV (sV p) = p := fun p => by
    apply Fin.ext; have := p.isLt; simp only [sV, fvN]; omega
  have adj : ∀ p q, Adj p q → Adj (sV p) (sV q) := fun p q h => by
    have := p.isLt; have := q.isLt
    unfold Adj at *; simp only [sV, fvN] at *; omega
  exact ⟨inv, inv, adj, adj⟩

theorem autoH : GridAuto sH sH := by
  have inv : ∀ p, sH (sH p) = p := fun p => by
    apply Fin.ext; have := p.isLt; simp only [sH, fhN]; omega
  have adj : ∀ p q, Adj p q → Adj (sH p) (sH q) := fun p q h => by
    have := p.isLt; have := q.isLt
    unfold Adj at *; simp only [sH, fhN] at *; omega
  exact ⟨inv, inv, adj, adj⟩

theorem autoT : GridAuto sT sT := by
  have inv : ∀ p, sT (sT p) = p := fun p => by
    apply Fin.ext; have := p.isLt; simp only [sT, tpN]; omega
  have adj : ∀ p q, Adj p q → Adj (sT p) (sT q) := fun p q h => by
    have := p.isLt; have := q.isLt
    unfold Adj at *; simp only [sT, tpN] at *; omega
  exact ⟨inv, inv, adj, adj⟩

theorem toBoard_flipV (b w : Nat) : toBoard (flipV b) (flipV w) = pull sV (toBoard b w) := by
  funext p
  simp only [toBoard, pull, sV, testBit_flipV _ _ p.isLt]

theorem toBoard_flipH (b w : Nat) : toBoard (flipH b) (flipH w) = pull sH (toBoard b w) := by
  funext p
  simp only [toBoard, pull, sH, testBit_flipH _ _ p.isLt]

theorem toBoard_transp (b w : Nat) : toBoard (transp b) (transp w) = pull sT (toBoard b w) := by
  funext p
  simp only [toBoard, pull, sT, testBit_transp _ _ p.isLt]

theorem toBoard_rev16 (b w : Nat) : toBoard (rev16 b) (rev16 w) = pull sH (pull sV (toBoard b w)) := by
  unfold rev16
  rw [toBoard_flipH, toBoard_flipV]

/-! ### d8Match -/

theorem d8Match_rel {b w b' w' : Nat} (h : d8Match b w b' w' = true) : D8Rel (toBoard b w) (toBoard b' w') := by
  unfold d8Match at h
  simp only [beq_eq_decide, Bool.cond_true_left, Bool.cond_false_right, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have r0 := D8Rel.refl (toBoard b w)
  have rT : D8Rel (toBoard b w) (toBoard (transp b) (transp w)) := by
    rw [toBoard_transp]; exact r0.step autoT
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact r0
  · rw [toBoard_flipV]; exact r0.step autoV
  · rw [toBoard_flipH]; exact r0.step autoH
  · rw [toBoard_rev16]; exact (r0.step autoV).step autoH
  · exact rT
  · rw [toBoard_flipV]; exact rT.step autoV
  · rw [toBoard_flipH]; exact rT.step autoH
  · rw [toBoard_rev16]; exact (rT.step autoV).step autoH

/-- D8 invariance: if (b', w') is a D8 image of (b, w), then c wins on one board iff c wins on the other. -/
theorem d8_wins_iff {b w b' w' : Nat} (h : d8Match b w b' w' = true) (c : Color) :
    Wins (toBoard b w) c ↔ Wins (toBoard b' w') c :=
  (d8Match_rel h).wins_iff c

/-- D8 invariance (losing). -/
theorem d8_loses_iff {b w b' w' : Nat} (h : d8Match b w b' w' = true) (c : Color) :
    Loses (toBoard b w) c ↔ Loses (toBoard b' w') c :=
  (d8Match_rel h).loses_iff c

end NoGo4
