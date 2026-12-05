/-
Strong4.Lemmas -- lemmas that collect the shard theorems along the shape of the directories and the tables.   (The only hand-written file of Strong4/.)

The theorem of an entry shard states the table of the next rank not as lookupL E (r+1) but through its directory constant D
(D.find).  In this way a shard module imports only the directory of the next rank, not the whole table.
entOK_cons' joins the two forms: if lookupL E (r+1) k = D.find k at every point (closed by rfl), the checks are the same.
-/
import NoGo4.StrongCert
namespace Strong4
open NoGo4

theorem allP_shard {P : Tr → Prop} {t : Tr} (h : P t) : (Dir.shard t).AllP P := by
  unfold Dir.AllP; exact h

theorem allP_split {P : Tr → Prop} {l r : Dir} {k : Nat} (hl : l.AllP P) (hr : r.AllP P) :
    (Dir.split l k r).AllP P := by
  unfold Dir.AllP; exact ⟨hl, hr⟩

/-- Another form of EntOK.cons: from shard checks that state the tables of the next rank through the directories D, LD. -/
theorem entOK_cons' {E L : List Dir} {r : Nat} {d : Dir} {ds : List Dir} {D LD : Dir}
    (hE : ∀ k, lookupL E (r+1) k = D.find k) (hL : ∀ k, lookupL L (r+1) k = LD.find k)
    (h1 : d.AllP (fun t => t.all (entryCheck r D.find LD.find) = true))
    (h2 : EntOK E L (r+1) ds) : EntOK E L r (d :: ds) := by
  have e1 : lookupL E (r+1) = D.find := funext hE
  have e2 : lookupL L (r+1) = LD.find := funext hL
  refine EntOK.cons ?_ h2
  rw [e1, e2]; exact h1

end Strong4
