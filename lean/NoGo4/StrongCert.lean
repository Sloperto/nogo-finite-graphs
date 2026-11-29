/-
NoGo4.StrongCert -- 샤드로 나뉜 표에서 인증 조건을 조립한다.   (Stage 2a)

표는 rank 마다 디렉터리 하나 (Dir) 이고, 디렉터리의 잎이 샤드 (Tr) 다.
  lookupL E r k   : 디렉터리 목록 E 의 r 번째에서 열쇠 k 를 찾는다.
  EntOK E L 0 E   : 엔트리 표 E 의 모든 샤드 t 가 t.all (entryCheck r (lookupL E (r+1)) (lookupL L (r+1))) = true
  LeafOK L        : 단말 표 L 의 모든 샤드 t 가 t.all leafCheck = true
샤드마다 정리 하나 (by decide +kernel) 를 만들고, 디렉터리 모양대로 모으면 EntOK / LeafOK 가 된다.
  strong_of_lists : EntOK E L 0 E → LeafOK L → 빈 판이 E 에 있다 → StrongValueCorrect (evalBoardWith (lookupL E))
-/
import NoGo4.StrongSound
namespace NoGo4

/-- 빈 디렉터리. -/
def Dir.empty : Dir := Dir.shard Tr.leaf

/-- 디렉터리 목록의 r 번째에서 열쇠 k 를 찾는다. -/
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

/-- rank r 부터 시작하는 디렉터리 목록 ds 의 모든 샤드가 엔트리 검사를 통과한다. -/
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

/-- 단말 표의 모든 샤드가 단말 검사를 통과한다. -/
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

/-- 빈 디렉터리는 어떤 검사든 통과한다. -/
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

/-- 샤드별 검사가 모두 통과했고 빈 판이 표에 있으면, 표에서 만든 값 함수는 모든 도달 국면에서 옳다. -/
theorem strong_of_lists {E L : List Dir} (hE : EntOK E L 0 E) (hL : LeafOK L)
    (hroot : (lookupL E 0 (canonKey 0 0 true)).isSome = true) :
    StrongValueCorrect (evalBoardWith (lookupL E)) :=
  strong_sound (cert_of_lists hE hL hroot)

/-! ### 항목별 정리에서 샤드의 검사를 조립한다

T6 단말은 샤드 전체를 커널 계산 하나로 묶지 않는다: T6 한 번에 2^16 비트짜리 수가 많이 생기고,
선언 하나를 검사하는 동안에는 커널의 캐시가 그것들을 붙들고 있어 메모리가 단말 수에 비례해 쌓인다
(실측: 단말 150개에서 3 GB 초과).  그래서 단말마다 정리 하나 (leafCheck k x = true) 를 만들고
아래 두 보조정리로 나무 모양대로 모은다. -/

theorem Tr.all_leaf {p : Nat → Nat → Bool} : Tr.leaf.all p = true := by unfold Tr.all; rfl

theorem Tr.all_node {p : Nat → Nat → Bool} {l r : Tr} {k v : Nat} (h : p k v = true)
    (hl : l.all p = true) (hr : r.all p = true) : (Tr.node l k v r).all p = true := by
  unfold Tr.all
  rw [h, hl, hr]
  rfl

/-- okBoard 계산 하나로 유효한 마스크 쌍임을 얻는다. -/
theorem pos_of_okBoard {b w : Nat} (h : okBoard b w = true) : Pos b w :=
  ⟨(okBoard_iff.1 h).1, (valid_iff (okBoard_iff.1 h).1).1 (okBoard_iff.1 h).2⟩

/-- 표의 엔트리 (열쇠 k, 값 v) 에서 값 함수 evalMask 가 표의 값과 같은 답을 낸다:
    그 판은 |A| >= 9 이고, 돌 수가 rank 와 같고, 정규형이고, 표에서 찾힌다.  (건전성 증명에는 쓰이지 않는 점검이다.) -/
def agreeCheck (lk : Nat → Nat → Option Nat) (k v : Nat) : Bool :=
  bif evalMask lk (kb k) (kw k) (kblk k) then nz v else !(nz v)

end NoGo4
