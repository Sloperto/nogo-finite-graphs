/-
NoGo4.StrongCert -- assembles the certification condition from a table split into shards.

The table is one directory (Dir) per rank, and the leaves of a directory are shards (Tr).
  lookupL E r k   : looks up the key k in the r-th directory of the list E.
  EntOK E L 0 E   : every shard t of the entry table E has t.all (entryCheck r (lookupL E (r+1)) (lookupL L (r+1))) = true
  LeafOK L        : every shard t of the terminal table L has t.all leafCheck = true
One theorem per shard (by decide +kernel), collected along the shape of the directory, gives EntOK / LeafOK.
  strong_of_lists : EntOK E L 0 E → LeafOK L → the empty board is in E → StrongValueCorrect (evalBoardWith (lookupL E))
-/
import NoGo4.StrongSound
namespace NoGo4

/-- The empty directory. -/
def Dir.empty : Dir := Dir.shard Tr.leaf

/-- Looks up the key k in the r-th directory of the list. -/
def lookupL : List Dir → Nat → Nat → Option Nat
  | [], _, _ => none
  | d :: _, 0, k => d.find k
  | _ :: ds, r+1, k => lookupL ds r k

theorem lookupL_top : ∀ (ds : List Dir) (r k : Nat), ds.length ≤ r → lookupL ds r k = none
  | [], _, _, _ => by unfold lookupL; rfl
  | _ :: ds, 0, _, h => by simp at h
  | _ :: ds, r+1, k, h => by
    unfold lookupL
    exact lookupL_top ds r k (by simp at h; omega)

/-- Every shard of the list ds of directories, starting at rank r, passes the entry check. -/
def EntOK (E L : List Dir) : Nat → List Dir → Prop
  | _, [] => True
  | r, d :: ds =>
    d.AllP (fun t => t.all (entryCheck r (lookupL E (r+1)) (lookupL L (r+1))) = true) ∧ EntOK E L (r+1) ds

theorem EntOK.cons {E L : List Dir} {r : Nat} {d : Dir} {ds : List Dir}
    (h1 : d.AllP (fun t => t.all (entryCheck r (lookupL E (r+1)) (lookupL L (r+1))) = true))
    (h2 : EntOK E L (r+1) ds) : EntOK E L r (d :: ds) := ⟨h1, h2⟩

theorem EntOK.nil {E L : List Dir} {r : Nat} : EntOK E L r [] := True.intro

theorem EntOK.get {E L : List Dir} : ∀ {r0 : Nat} {ds : List Dir}, EntOK E L r0 ds → ∀ {r k v : Nat},
    lookupL ds r k = some v →
    entryCheck (r0 + r) (lookupL E (r0 + r + 1)) (lookupL L (r0 + r + 1)) k v = true
  | _, [], _, r, k, v, h => by unfold lookupL at h; cases h
  | r0, d :: ds, hok, 0, k, v, h => by
    unfold lookupL at h
    exact Dir.find_all h hok.1
  | r0, d :: ds, hok, r+1, k, v, h => by
    unfold lookupL at h
    have := EntOK.get hok.2 h
    have e : r0 + 1 + r = r0 + (r + 1) := by omega
    rw [e] at this
    exact this

/-- Every shard of the terminal table passes the terminal check. -/
def LeafOK : List Dir → Prop
  | [] => True
  | d :: ds => d.AllP (fun t => t.all leafCheck = true) ∧ LeafOK ds

theorem LeafOK.cons {d : Dir} {ds : List Dir} (h1 : d.AllP (fun t => t.all leafCheck = true)) (h2 : LeafOK ds) :
    LeafOK (d :: ds) := ⟨h1, h2⟩

theorem LeafOK.nil : LeafOK [] := True.intro

theorem LeafOK.get : ∀ {ds : List Dir}, LeafOK ds → ∀ {r k x : Nat}, lookupL ds r k = some x →
    leafCheck k x = true
  | [], _, r, k, x, h => by unfold lookupL at h; cases h
  | d :: ds, hok, 0, k, x, h => by
    unfold lookupL at h
    exact Dir.find_all h hok.1
  | d :: ds, hok, r+1, k, x, h => by
    unfold lookupL at h
    exact LeafOK.get hok.2 h

/-- The empty directory passes every check. -/
theorem Dir.empty_allP (p : Nat → Nat → Bool) : Dir.empty.AllP (fun t => t.all p = true) := by
  unfold Dir.empty Dir.AllP Tr.all; rfl

theorem valCert_of_lists {E L : List Dir} (hE : EntOK E L 0 E) (hL : LeafOK L) :
    ValCert E.length (lookupL E) (lookupL L) :=
  ⟨fun r k h => lookupL_top E r k h,
   fun r k v h => by have := hE.get h; rw [Nat.zero_add] at this; exact this,
   fun _ _ _ h => hL.get h⟩

theorem cert_of_lists {E L : List Dir} (hE : EntOK E L 0 E) (hL : LeafOK L)
    (hroot : (lookupL E 0 (canonKey 0 0 true)).isSome = true) : Cert E.length (lookupL E) (lookupL L) :=
  ⟨valCert_of_lists hE hL, hroot⟩

/-- If all shard checks pass and the empty board is in the table, the value function built from the table is correct at every reachable position. -/
theorem strong_of_lists {E L : List Dir} (hE : EntOK E L 0 E) (hL : LeafOK L)
    (hroot : (lookupL E 0 (canonKey 0 0 true)).isSome = true) :
    StrongValueCorrect (evalBoardWith (lookupL E)) :=
  strong_sound (cert_of_lists hE hL hroot)

/-! ### Assembling the check of a shard from theorems per item

T6 terminals are not bundled into one kernel computation per shard: one T6 evaluation creates many numbers of 2^16 bits,
and while one declaration is being checked the kernel's cache holds on to them, so memory grows in proportion to the number of terminals
(measured: more than 3 GB at 150 terminals).  Therefore there is one theorem per terminal (leafCheck k x = true), and
the two lemmas below collect them along the shape of the tree. -/

theorem Tr.all_leaf {p : Nat → Nat → Bool} : Tr.leaf.all p = true := by unfold Tr.all; rfl

theorem Tr.all_node {p : Nat → Nat → Bool} {l r : Tr} {k v : Nat} (h : p k v = true)
    (hl : l.all p = true) (hr : r.all p = true) : (Tr.node l k v r).all p = true := by
  unfold Tr.all
  rw [h, hl, hr]
  rfl

/-- One okBoard computation gives that the pair of masks is valid. -/
theorem pos_of_okBoard {b w : Nat} (h : okBoard b w = true) : Pos b w :=
  ⟨(okBoard_iff.1 h).1, (valid_iff (okBoard_iff.1 h).1).1 (okBoard_iff.1 h).2⟩

/-- At a table entry (key k, value v) the value function evalMask gives the same answer as the table value:
    the board has |A| >= 9, its number of stones equals the rank, it is canonical, and it is found in the table.  (A check that the soundness proof does not use.) -/
def agreeCheck (lk : Nat → Nat → Option Nat) (k v : Nat) : Bool :=
  bif evalMask lk (kb k) (kw k) (kblk k) then nz v else !(nz v)

end NoGo4
