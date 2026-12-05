/-
NoGo4.D8Canon -- the eight D8 images, the canonical key, D8 invariance of the number of active points.

  img k x          : the k-th D8 image of the mask x (k < 8; same order as d8Match)
  pm k i           : the point map of that image.  (img k x).testBit i = x.testBit (pm k i)
  img_img, img_inv : the eight images are closed under composition and inverse (checked by a kernel computation of the table of point maps)
  key, canonKey    : the key of a position (black mask, white mask, side to move) and its minimum over D8
  canon_img        : canonKey is D8 invariant
  small            : at most 8 active points (the condition of T6).  small_img, small_put, small_of_stones
-/
import NoGo4.Cert
namespace NoGo4

theorem cases8 {k : Nat} (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

/-! ### The eight images -/

/-- The k-th D8 image of the mask x. -/
def img (k x : Nat) : Nat :=
  match k with
  | 0 => x
  | 1 => flipV x
  | 2 => flipH x
  | 3 => rev16 x
  | 4 => transp x
  | 5 => flipV (transp x)
  | 6 => flipH (transp x)
  | _ => rev16 (transp x)

/-- The point map of the k-th image: the point i of the image gets the point pm k i of the original board. -/
def pm (k i : Nat) : Nat :=
  match k with
  | 0 => i
  | 1 => fvN i
  | 2 => fhN i
  | 3 => fvN (fhN i)
  | 4 => tpN i
  | 5 => tpN (fvN i)
  | 6 => tpN (fhN i)
  | _ => tpN (fvN (fhN i))

theorem fvN_lt {i : Nat} (h : i < 16) : fvN i < 16 := by unfold fvN; omega
theorem fhN_lt {i : Nat} (h : i < 16) : fhN i < 16 := by unfold fhN; omega
theorem tpN_lt {i : Nat} (h : i < 16) : tpN i < 16 := by unfold tpN; omega

theorem pm_lt {k i : Nat} (hk : k < 8) (hi : i < 16) : pm k i < 16 := by
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hi
  · exact fvN_lt hi
  · exact fhN_lt hi
  · exact fvN_lt (fhN_lt hi)
  · exact tpN_lt hi
  · exact tpN_lt (fvN_lt hi)
  · exact tpN_lt (fhN_lt hi)
  · exact tpN_lt (fvN_lt (fhN_lt hi))

theorem flipV_lt (x : Nat) : flipV x < 65536 := by
  unfold flipV
  simp only [raw_and, raw_or, raw_shl, raw_shr]
  have h1 : (x &&& 0x000F) <<< 12 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x000F; omega
  have h2 : (x &&& 0x00F0) <<< 4 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x00F0; omega
  exact or_lt (or_lt h1 h2) (or_lt (and_lt_right _ (by decide)) (and_lt_right _ (by decide)))

theorem transp_lt (x : Nat) : transp x < 65536 := by
  unfold transp
  simp only [raw_and, raw_or, raw_shl, raw_shr]
  have h1 : (x &&& 0x0842) <<< 3 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x0842; omega
  have h2 : (x &&& 0x0084) <<< 6 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x0084; omega
  have h3 : (x &&& 0x0008) <<< 9 < 65536 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right x 0x0008; omega
  exact or_lt (or_lt (and_lt_right _ (by decide)) (or_lt h1 (and_lt_right _ (by decide))))
    (or_lt (or_lt h2 (and_lt_right _ (by decide))) (or_lt h3 (and_lt_right _ (by decide))))

theorem img_lt {k x : Nat} (hk : k < 8) (hx : x < 65536) : img k x < 65536 := by
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx
  · exact flipV_lt x
  · exact flipH_lt x
  · exact flipH_lt _
  · exact transp_lt x
  · exact flipV_lt _
  · exact flipH_lt _
  · exact flipH_lt _

theorem testBit_img {k : Nat} (hk : k < 8) (x : Nat) {i : Nat} (hi : i < 16) :
    (img k x).testBit i = x.testBit (pm k i) := by
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact testBit_flipV x i hi
  · exact testBit_flipH x i hi
  · show (flipH (flipV x)).testBit i = x.testBit (fvN (fhN i))
    rw [testBit_flipH _ _ hi, testBit_flipV _ _ (fhN_lt hi)]
  · exact testBit_transp x i hi
  · show (flipV (transp x)).testBit i = x.testBit (tpN (fvN i))
    rw [testBit_flipV _ _ hi, testBit_transp _ _ (fvN_lt hi)]
  · show (flipH (transp x)).testBit i = x.testBit (tpN (fhN i))
    rw [testBit_flipH _ _ hi, testBit_transp _ _ (fhN_lt hi)]
  · show (flipH (flipV (transp x))).testBit i = x.testBit (tpN (fvN (fhN i)))
    rw [testBit_flipH _ _ hi, testBit_flipV _ _ (fhN_lt hi), testBit_transp _ _ (fvN_lt (fhN_lt hi))]

/-! ### Closed under composition and inverse -/

/-- Composition table of the point maps: the composition of two of the eight maps is again one of the eight. -/
theorem pm_closure : ∀ k, k < 8 → ∀ j, j < 8 → ∃ m, m < 8 ∧ ∀ i, i < 16 → pm k (pm j i) = pm m i := by
  decide +kernel

/-- Inverses of the point maps: each of the eight maps has its inverse among the eight. -/
theorem pm_inverse : ∀ k, k < 8 → ∃ m, m < 8 ∧ ∀ i, i < 16 → pm k (pm m i) = i := by
  decide +kernel

theorem img_img {k j : Nat} (hk : k < 8) (hj : j < 8) :
    ∃ m, m < 8 ∧ ∀ x, x < 65536 → img j (img k x) = img m x := by
  obtain ⟨m, hm, h⟩ := pm_closure k hk j hj
  refine ⟨m, hm, fun x hx => eq_of_testBit16 (img_lt hj (img_lt hk hx)) (img_lt hm hx) (fun i hi => ?_)⟩
  rw [testBit_img hj _ hi, testBit_img hk _ (pm_lt hj hi), testBit_img hm _ hi, h i hi]

theorem img_inv {k : Nat} (hk : k < 8) :
    ∃ m, m < 8 ∧ ∀ x, x < 65536 → img m (img k x) = x := by
  obtain ⟨m, hm, h⟩ := pm_inverse k hk
  refine ⟨m, hm, fun x hx => eq_of_testBit16 (img_lt hm (img_lt hk hx)) hx (fun i hi => ?_)⟩
  rw [testBit_img hm _ hi, testBit_img hk _ (pm_lt hm hi), h i hi]

/-! ### Board level -/

theorem toBoard_img {k : Nat} (hk : k < 8) :
    ∃ σ τ : Pt → Pt, GridAuto σ τ ∧ (∀ p : Pt, (σ p).val = pm k p.val) ∧
      ∀ b w, toBoard (img k b) (img k w) = pull σ (toBoard b w) := by
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun p => p, fun p => p, GridAuto.id, fun _ => rfl, fun _ _ => rfl⟩
  · exact ⟨sV, sV, autoV, fun _ => rfl, toBoard_flipV⟩
  · exact ⟨sH, sH, autoH, fun _ => rfl, toBoard_flipH⟩
  · exact ⟨fun p => sV (sH p), fun p => sH (sV p), autoV.comp autoH, fun _ => rfl, toBoard_rev16⟩
  · exact ⟨sT, sT, autoT, fun _ => rfl, toBoard_transp⟩
  · exact ⟨fun p => sT (sV p), fun p => sV (sT p), autoT.comp autoV, fun _ => rfl,
      fun b w => by show toBoard (flipV (transp b)) (flipV (transp w)) = _; rw [toBoard_flipV, toBoard_transp]; rfl⟩
  · exact ⟨fun p => sT (sH p), fun p => sH (sT p), autoT.comp autoH, fun _ => rfl,
      fun b w => by show toBoard (flipH (transp b)) (flipH (transp w)) = _; rw [toBoard_flipH, toBoard_transp]; rfl⟩
  · exact ⟨fun p => sT (sV (sH p)), fun p => sH (sV (sT p)), autoT.comp (autoV.comp autoH), fun _ => rfl,
      fun b w => by show toBoard (rev16 (transp b)) (rev16 (transp w)) = _; rw [toBoard_rev16, toBoard_transp]; rfl⟩

theorem OkM.img {b w : Nat} (h : OkM b w) {k : Nat} (hk : k < 8) : OkM (img k b) (img k w) := by
  refine ⟨img_lt hk h.hb, img_lt hk h.hw, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 16
  · rw [testBit_img hk _ hi, testBit_img hk _ hi]
    cases hb : b.testBit (pm k i) with
    | false => rfl
    | true => rw [disj_bit h.disj hb]; rfl
  · rw [testBit_of_lt16 (img_lt hk h.hb) (by omega)]; rfl

theorem valid_img {b w k : Nat} (hk : k < 8) :
    Valid (toBoard (img k b) (img k w)) ↔ Valid (toBoard b w) := by
  obtain ⟨σ, τ, hσ, _, he⟩ := toBoard_img hk
  rw [he]; exact valid_pull_iff hσ

theorem wins_img {b w k : Nat} (hk : k < 8) (c : Color) :
    Wins (toBoard (img k b) (img k w)) c ↔ Wins (toBoard b w) c := by
  obtain ⟨σ, τ, hσ, _, he⟩ := toBoard_img hk
  rw [he]; exact wins_pull_iff hσ

theorem loses_img {b w k : Nat} (hk : k < 8) (c : Color) :
    Loses (toBoard (img k b) (img k w)) c ↔ Loses (toBoard b w) c := by
  obtain ⟨σ, τ, hσ, _, he⟩ := toBoard_img hk
  rw [he]; exact loses_pull_iff hσ

/-! ### Keys -/

/-- The key of the position (black mask b, white mask w, blk = Black to move). -/
def key (b w : Nat) (blk : Bool) : Nat :=
  Nat.add (Nat.add b (Nat.mul 65536 w)) (bif blk then 4294967296 else 0)

/-- Recovers the black mask, the white mask and the side to move from a key. -/
def kb (k : Nat) : Nat := Nat.mod k 65536
def kw (k : Nat) : Nat := Nat.mod (Nat.div k 65536) 65536
def kblk (k : Nat) : Bool := Nat.ble 4294967296 k

theorem key_eq (b w : Nat) (blk : Bool) :
    key b w blk = b + 65536 * w + (if blk = true then 4294967296 else 0) := by
  cases blk <;> rfl

theorem kb_key {b w : Nat} (blk : Bool) (hb : b < 65536) : kb (key b w blk) = b := by
  show (key b w blk) % 65536 = b
  rw [key_eq]; cases blk <;> simp <;> omega

theorem kw_key {b w : Nat} (blk : Bool) (hb : b < 65536) (hw : w < 65536) : kw (key b w blk) = w := by
  show (key b w blk) / 65536 % 65536 = w
  rw [key_eq]; cases blk <;> simp <;> omega

theorem kblk_key {b w : Nat} (blk : Bool) (hb : b < 65536) (hw : w < 65536) : kblk (key b w blk) = blk := by
  unfold kblk
  rw [ble_eq_decide, key_eq]
  cases blk <;> simp <;> omega

/-- The smaller of the two. -/
def min2 (a b : Nat) : Nat := bif Nat.ble a b then a else b

theorem min2_eq (a b : Nat) : min2 a b = min a b := by
  unfold min2
  rw [ble_eq_decide]
  by_cases h : a ≤ b <;> simp [h, Nat.min_def]

/-- Canonical key: the smallest of the keys of the eight images. -/
def canonKey (b w : Nat) (blk : Bool) : Nat :=
  min2 (min2 (min2 (key b w blk) (key (flipV b) (flipV w) blk))
             (min2 (key (flipH b) (flipH w) blk) (key (rev16 b) (rev16 w) blk)))
       (min2 (min2 (key (transp b) (transp w) blk) (key (flipV (transp b)) (flipV (transp w)) blk))
             (min2 (key (flipH (transp b)) (flipH (transp w)) blk) (key (rev16 (transp b)) (rev16 (transp w)) blk)))

theorem canonKey_eq (b w : Nat) (blk : Bool) :
    canonKey b w blk =
      min (min (min (key (img 0 b) (img 0 w) blk) (key (img 1 b) (img 1 w) blk))
               (min (key (img 2 b) (img 2 w) blk) (key (img 3 b) (img 3 w) blk)))
          (min (min (key (img 4 b) (img 4 w) blk) (key (img 5 b) (img 5 w) blk))
               (min (key (img 6 b) (img 6 w) blk) (key (img 7 b) (img 7 w) blk))) := by
  unfold canonKey
  simp only [min2_eq]
  rfl

theorem canon_le (b w : Nat) (blk : Bool) {k : Nat} (hk : k < 8) :
    canonKey b w blk ≤ key (img k b) (img k w) blk := by
  rw [canonKey_eq]
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem canon_mem (b w : Nat) (blk : Bool) :
    ∃ k, k < 8 ∧ canonKey b w blk = key (img k b) (img k w) blk := by
  rw [canonKey_eq]
  have h : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Nat,
      let c := min (min (min a0 a1) (min a2 a3)) (min (min a4 a5) (min a6 a7))
      c = a0 ∨ c = a1 ∨ c = a2 ∨ c = a3 ∨ c = a4 ∨ c = a5 ∨ c = a6 ∨ c = a7 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7; show _ ∨ _; omega
  rcases h (key (img 0 b) (img 0 w) blk) (key (img 1 b) (img 1 w) blk) (key (img 2 b) (img 2 w) blk)
      (key (img 3 b) (img 3 w) blk) (key (img 4 b) (img 4 w) blk) (key (img 5 b) (img 5 w) blk)
      (key (img 6 b) (img 6 w) blk) (key (img 7 b) (img 7 w) blk) with e | e | e | e | e | e | e | e
  · exact ⟨0, by decide, e⟩
  · exact ⟨1, by decide, e⟩
  · exact ⟨2, by decide, e⟩
  · exact ⟨3, by decide, e⟩
  · exact ⟨4, by decide, e⟩
  · exact ⟨5, by decide, e⟩
  · exact ⟨6, by decide, e⟩
  · exact ⟨7, by decide, e⟩

/-- The canonical key is D8 invariant. -/
theorem canon_img {b w : Nat} (hb : b < 65536) (hw : w < 65536) (blk : Bool) {k : Nat} (hk : k < 8) :
    canonKey (img k b) (img k w) blk = canonKey b w blk := by
  apply Nat.le_antisymm
  · obtain ⟨j, hj, ej⟩ := canon_mem b w blk
    obtain ⟨m, hm, hinv⟩ := img_inv hk
    obtain ⟨n, hn, hcomp⟩ := img_img hm hj
    have e1 : img j b = img n (img k b) := by
      rw [← hcomp _ (img_lt hk hb), hinv b hb]
    have e2 : img j w = img n (img k w) := by
      rw [← hcomp _ (img_lt hk hw), hinv w hw]
    rw [ej, e1, e2]
    exact canon_le _ _ blk hn
  · obtain ⟨j, hj, ej⟩ := canon_mem (img k b) (img k w) blk
    obtain ⟨n, hn, hcomp⟩ := img_img hk hj
    rw [ej, hcomp b hb, hcomp w hw]
    exact canon_le _ _ blk hn

/-! ### Number of active points -/

/-- There are at most 8 active points (points where at least one side can move): the condition under which T6 applies. -/
def small (b w : Nat) : Bool := Nat.ble (cnt (activeMask b w) 16) 8

/-- The number of stones. -/
def stones (b w : Nat) : Nat := cnt (b .|. w) 16

theorem legalAt_img {b w : Nat} (h : OkM b w) {k : Nat} (hk : k < 8) (blk : Bool) {i : Nat} (hi : i < 16) :
    legalAt (img k b) (img k w) blk i = legalAt b w blk (pm k i) := by
  obtain ⟨σ, τ, hσ, hv, he⟩ := toBoard_img hk
  have h1 : legalAt (img k b) (img k w) blk i = true ↔ Legal (toBoard (img k b) (img k w)) (col blk) ⟨i, hi⟩ :=
    legalAt_iff (h.img hk) blk ⟨i, hi⟩
  have h2 : legalAt b w blk (pm k i) = true ↔ Legal (toBoard b w) (col blk) (σ ⟨i, hi⟩) := by
    have := legalAt_iff h blk (σ ⟨i, hi⟩)
    rw [hv] at this
    exact this
  rw [he b w, legal_pull hσ] at h1
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)

theorem activeMask_img {b w : Nat} (h : OkM b w) {k : Nat} (hk : k < 8) :
    activeMask (img k b) (img k w) = img k (activeMask b w) := by
  apply eq_of_testBit16 (active_lt _ _) (img_lt hk (active_lt _ _))
  intro i hi
  rw [testBit_img hk _ hi]
  apply Bool.eq_iff_iff.2
  rw [active_iff, active_iff, legalAt_img h hk true hi, legalAt_img h hk false hi]
  exact ⟨fun ⟨_, hl⟩ => ⟨pm_lt hk hi, hl⟩, fun ⟨_, hl⟩ => ⟨hi, hl⟩⟩

theorem cond_succ (c : Bool) (n : Nat) : (bif c then Nat.succ n else n) = n + c.toNat := by
  cases c <;> rfl

/-- The number of elements is D8 invariant. -/
theorem cnt_img {k : Nat} (hk : k < 8) (x : Nat) : cnt (img k x) 16 = cnt x 16 := by
  have h : ∀ i, i < 16 → (img k x).testBit i = x.testBit (pm k i) := fun i hi => testBit_img hk x hi
  simp only [cnt, tb_eq, cond_succ, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  rcases cases8 hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pm, fvN, fhN, tpN, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod] <;> omega

theorem small_img {b w : Nat} (h : OkM b w) {k : Nat} (hk : k < 8) :
    small (img k b) (img k w) = small b w := by
  unfold small
  rw [activeMask_img h hk, cnt_img hk]

/-- Placing one more stone does not increase the active points. -/
theorem small_put {b w : Nat} (h : OkM b w) (blk : Bool) {q : Nat} (hq : q < 16)
    (he : (b ||| w).testBit q = false) (hs : small b w = true) :
    small (putM b w blk q).1 (putM b w blk q).2 = true := by
  have hok' := h.put blk hq he
  have hsub : Sub (activeMask (putM b w blk q).1 (putM b w blk q).2) (activeMask b w) := by
    intro i hi
    obtain ⟨hi16, hl⟩ := active_iff.1 hi
    cases blk with
    | true =>
      have e : (putM b w true q) = (b ||| bit q, w ||| 0) := by simp [putM]
      rw [e] at hok' hl
      rcases hl with hl | hl
      · exact legal_persist hok' hi16 hl
      · exact legal_persist hok' hi16 hl
    | false =>
      have e : (putM b w false q) = (b ||| 0, w ||| bit q) := by simp [putM]
      rw [e] at hok' hl
      rcases hl with hl | hl
      · exact legal_persist hok' hi16 hl
      · exact legal_persist hok' hi16 hl
  have hc := cnt_mono hsub 16
  unfold small at hs ⊢
  rw [ble_eq_decide] at hs ⊢
  have : cnt (activeMask b w) 16 ≤ 8 := by simpa using hs
  simp; omega

theorem cnt_emp {b w : Nat} (h : OkM b w) : ∀ k, k ≤ 16 → cnt (emp b w) k + cnt (b ||| w) k = k
  | 0, _ => rfl
  | k+1, hk => by
    have ih := cnt_emp h k (by omega)
    rw [cnt_succ, cnt_succ, tb_eq, tb_eq, testBit_emp h, Nat.testBit_or]
    have hk16 : k < 16 := by omega
    cases hb : b.testBit k <;> cases hw : w.testBit k <;> simp [hk16] <;> omega

/-- With 8 or more stones there are at most 8 active points. -/
theorem small_of_stones {b w : Nat} (h : OkM b w) (hs : 8 ≤ stones b w) : small b w = true := by
  have h1 := cnt_mono (active_sub_emp h) 16
  have h2 := cnt_emp h 16 (Nat.le_refl _)
  have hs' : 8 ≤ cnt (b ||| w) 16 := hs
  unfold small
  rw [ble_eq_decide]
  simp; omega

theorem stones_put {b w : Nat} (blk : Bool) {q : Nat} (hq : q < 16) (he : (b ||| w).testBit q = false) :
    stones (putM b w blk q).1 (putM b w blk q).2 = stones b w + 1 := by
  have e : (putM b w blk q).1 ||| (putM b w blk q).2 = (b ||| w) ||| bit q := by
    cases blk
    · show b ||| (w ||| bit q) = (b ||| w) ||| bit q
      rw [Nat.or_assoc]
    · show (b ||| bit q) ||| w = (b ||| w) ||| bit q
      rw [Nat.or_assoc, Nat.or_comm (bit q) w, Nat.or_assoc]
  show cnt ((putM b w blk q).1 ||| (putM b w blk q).2) 16 = cnt (b ||| w) 16 + 1
  rw [e, cnt_or_bit he 16]
  simp [hq]

/-! ### T6 and small -/

theorem small_of_t6Wins {b w : Nat} {blk : Bool} (h : t6MoverWins b w blk = true) : small b w = true := by
  unfold t6MoverWins at h
  unfold small
  cases hs : Nat.ble (cnt (activeMask b w) 16) 8 with
  | true => rfl
  | false => rw [hs] at h; cases h

theorem small_of_t6Loses {b w : Nat} {blk : Bool} (h : t6MoverLoses b w blk = true) : small b w = true := by
  unfold t6MoverLoses at h
  unfold small
  cases hs : Nat.ble (cnt (activeMask b w) 16) 8 with
  | true => rfl
  | false => rw [hs] at h; cases h

/-- With at most 8 active points one of the two T6 tests is true. -/
theorem t6_total {b w : Nat} {blk : Bool} (hs : small b w = true) (h : t6MoverLoses b w blk = false) :
    t6MoverWins b w blk = true := by
  unfold small at hs
  unfold t6MoverLoses at h
  unfold t6MoverWins
  rw [hs] at h ⊢
  simp only [cond_t] at h ⊢
  rw [h]
  rfl

end NoGo4
