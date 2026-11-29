/-
Strong4.Lemmas -- 샤드별 정리를 디렉터리와 표의 모양대로 모으는 보조정리.   (Stage 2b, 손으로 쓴 파일)

엔트리 샤드의 정리는 다음 rank 의 표를 lookupL E (r+1) 이 아니라 그 디렉터리 상수 D 로 적는다
(D.find).  그래야 샤드 모듈이 표 전체가 아니라 다음 rank 의 디렉터리만 불러온다.
entOK_cons' 가 두 꼴을 잇는다: 점마다 lookupL E (r+1) k = D.find k 이면 (rfl 로 닫힌다) 같은 검사다.
-/
import NoGo4.StrongCert
namespace Strong4
open NoGo4

theorem allP_shard {P : Tr → Prop} {t : Tr} (h : P t) : (Dir.shard t).AllP P := by
  unfold Dir.AllP; exact h

theorem allP_split {P : Tr → Prop} {l r : Dir} {k : Nat} (hl : l.AllP P) (hr : r.AllP P) :
    (Dir.split l k r).AllP P := by
  unfold Dir.AllP; exact ⟨hl, hr⟩

/-- EntOK.cons 의 다른 꼴: 다음 rank 의 표를 디렉터리 D, LD 로 적은 샤드 검사에서. -/
theorem entOK_cons' {E L : List Dir} {r : Nat} {d : Dir} {ds : List Dir} {D LD : Dir}
    (hE : ∀ k, lookupL E (r+1) k = D.find k) (hL : ∀ k, lookupL L (r+1) k = LD.find k)
    (h1 : d.AllP (fun t => t.all (entryCheck r D.find LD.find) = true))
    (h2 : EntOK E L (r+1) ds) : EntOK E L r (d :: ds) := by
  have e1 : lookupL E (r+1) = D.find := funext hE
  have e2 : lookupL L (r+1) = LD.find := funext hL
  refine EntOK.cons ?_ h2
  rw [e1, e2]; exact h1

end Strong4
