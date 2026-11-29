/-
NoGo4.StrongTable -- 강해결의 조회 구조, 엔트리 검사, 값 함수.   (Stage 2a)

  Tr, Dir            : 샤드 하나의 이진 탐색 나무와, 샤드들을 열쇠 구간으로 가르는 디렉터리
  entryCheck         : 표의 엔트리 하나에 대한 검사 (값 인증 + 도달 닫힘).  커널이 계산한다.
  leafCheck          : T6 단말 하나에 대한 검사 (T6 평가).  커널이 계산한다.
  evalMask           : 마스크 위의 값 함수.  |A| <= 8 이면 T6, 아니면 표.
  evalBoardWith lk   : 사양의 판 위의 값 함수 (계산 가능).  lk 는 표의 조회 함수다.

표의 값: 0 = 둘 차례인 쪽이 진다, m + 1 = 둘 차례인 쪽이 이긴다 (점 m 에 두면 상대가 진다).
단말의 값: 0 = 둘 차례인 쪽이 진다, 그 밖 = 이긴다.
조회 함수는 lk r k 꼴이다: r 은 돌의 수 (rank), k 는 정규형 열쇠.
-/
import NoGo4.D8Canon
namespace NoGo4

/-! ### 조회 구조 -/

/-- 샤드 하나: 열쇠로 정렬된 이진 탐색 나무.  (정렬돼 있지 않아도 건전성은 깨지지 않는다:
    find 가 돌려주는 것은 언제나 나무에 실제로 있는 (열쇠, 값) 이다.) -/
inductive Tr where
  | leaf : Tr
  | node (l : Tr) (k v : Nat) (r : Tr) : Tr

def Tr.find : Tr → Nat → Option Nat
  | .leaf, _ => none
  | .node l k v r, x =>
    bif Nat.beq x k then some v else bif Nat.ble k x then r.find x else l.find x

/-- 나무의 모든 (열쇠, 값) 이 검사 p 를 통과한다. -/
def Tr.all (p : Nat → Nat → Bool) : Tr → Bool
  | .leaf => true
  | .node l k v r => bif p k v then (bif l.all p then r.all p else false) else false

/-- 디렉터리: 열쇠가 k 미만이면 왼쪽, 아니면 오른쪽. -/
inductive Dir where
  | shard (t : Tr) : Dir
  | split (l : Dir) (k : Nat) (r : Dir) : Dir

def Dir.find : Dir → Nat → Option Nat
  | .shard t, x => t.find x
  | .split l k r, x => bif Nat.ble k x then r.find x else l.find x

/-- 디렉터리의 모든 샤드가 P 를 만족한다. -/
def Dir.AllP (P : Tr → Prop) : Dir → Prop
  | .shard t => P t
  | .split l _ r => l.AllP P ∧ r.AllP P

theorem Tr.find_all {p : Nat → Nat → Bool} : ∀ {t : Tr} {x v : Nat},
    t.find x = some v → t.all p = true → p x v = true
  | .leaf, x, v, h, _ => by unfold Tr.find at h; cases h
  | .node l k v' r, x, v, h, ha => by
    unfold Tr.find at h
    unfold Tr.all at ha
    obtain ⟨h1, h2⟩ := cond_false_split ha
    obtain ⟨h3, h4⟩ := cond_false_split h2
    cases hx : Nat.beq x k with
    | true =>
      rw [hx] at h
      have e : x = k := beq_true_iff.1 hx
      have e2 : v' = v := by simpa using h
      rw [e, ← e2]; exact h1
    | false =>
      rw [hx] at h
      cases hk : Nat.ble k x with
      | true => rw [hk] at h; exact Tr.find_all h h4
      | false => rw [hk] at h; exact Tr.find_all h h3

theorem Dir.find_all {p : Nat → Nat → Bool} : ∀ {d : Dir} {x v : Nat},
    d.find x = some v → d.AllP (fun t => t.all p = true) → p x v = true
  | .shard t, x, v, h, ha => Tr.find_all (by unfold Dir.find at h; exact h) (by unfold Dir.AllP at ha; exact ha)
  | .split l k r, x, v, h, ha => by
    unfold Dir.find at h
    unfold Dir.AllP at ha
    cases hk : Nat.ble k x with
    | true => rw [hk] at h; exact Dir.find_all h ha.2
    | false => rw [hk] at h; exact Dir.find_all h ha.1

/-! ### 엔트리 검사 -/

/-- 값이 있고 0 이 아니다. -/
def optNz (o : Option Nat) : Bool :=
  match o with
  | some x => nz x
  | none => false

/-- 값이 있고 0 이다. -/
def optZero (o : Option Nat) : Bool :=
  match o with
  | some x => Nat.beq x 0
  | none => false

theorem optNz_iff {o : Option Nat} : optNz o = true ↔ ∃ x, o = some x ∧ x ≠ 0 := by
  cases o with
  | none => simp [optNz]
  | some x => simp [optNz, nz_true_iff]

theorem optZero_iff {o : Option Nat} : optZero o = true ↔ o = some 0 := by
  cases o with
  | none => simp [optZero]
  | some x => simp [optZero]

/-- 둘 차례인 쪽 (blk 이면 흑) 이 q 에 둔 뒤의 국면의 정규형 열쇠. -/
def childKey (b w : Nat) (blk : Bool) (q : Nat) : Nat :=
  bif blk then canonKey (b .|. bit q) w false else canonKey b (w .|. bit q) true

/-- 자식의 값: 단말 표에 있으면 그 값, 없으면 엔트리 표의 값. -/
def childVal (lk lf : Nat → Option Nat) (ck : Nat) : Option Nat :=
  match lf ck with
  | some x => some x
  | none => lk ck

/-- q 에 둔 뒤의 판의 활성점이 8개 이하다. -/
def childSmall (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif blk then small (b .|. bit q) w else small b (w .|. bit q)

/-- q 가 합법수가 아니거나, 둔 뒤의 국면에서 상대 (그 국면의 둘 차례) 가 이긴다. -/
def winsAt (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif legalAt b w blk q then optNz (childVal lk lf (childKey b w blk q)) else true

/-- q 가 합법수가 아니거나, 둔 뒤의 국면이 표에 있거나, 단말 표에 있거나, 활성점이 8개 이하다. -/
def coveredAt (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (q : Nat) : Bool :=
  bif legalAt b w blk q then
    bif (lk (childKey b w blk q)).isSome then true else
    bif (lf (childKey b w blk q)).isSome then true else childSmall b w blk q
  else true

/-- 엔트리 (b, w, blk) 의 값 v 에 대한 검사.  r 은 이 엔트리의 rank, lk / lf 는 rank r + 1 의 조회 함수.
    v = 0     : 모든 합법수 뒤의 국면에서 상대가 이긴다 (자식은 모두 표나 단말 표에 있다).
    v = m + 1 : m 이 합법수이고 그 뒤의 국면에서 상대가 진다.  그리고 닫힘: 모든 합법수 뒤의 국면이
                표에 있거나 단말이다 (r >= 7 이면 자식의 돌이 8개 이상이라 따로 볼 것이 없다). -/
def entryCheckM (r : Nat) (lk lf : Nat → Option Nat) (b w : Nat) (blk : Bool) (v : Nat) : Bool :=
  bif Nat.beq v 0 then allUpto (winsAt lk lf b w blk) 16
  else
    bif Nat.ble v 16 then
      bif legalAt b w blk (Nat.sub v 1) then
        bif optZero (childVal lk lf (childKey b w blk (Nat.sub v 1))) then
          bif Nat.ble 7 r then true else allUpto (coveredAt lk lf b w blk) 16
        else false
      else false
    else false

/-- 열쇠 k, 값 v 인 엔트리의 검사. -/
def entryCheck (r : Nat) (lk lf : Nat → Option Nat) (k v : Nat) : Bool :=
  entryCheckM r lk lf (kb k) (kw k) (kblk k) v

/-- 열쇠 k, 값 x 인 T6 단말의 검사: T6 가 그 값을 낸다. -/
def leafCheck (k x : Nat) : Bool :=
  bif Nat.beq x 0 then t6MoverLoses (kb k) (kw k) (kblk k) else t6MoverWins (kb k) (kw k) (kblk k)

/-! ### 값 함수 -/

/-- 마스크 위의 값 함수: 둘 차례인 쪽 (blk 이면 흑) 이 이기면 true. -/
def evalMask (lk : Nat → Nat → Option Nat) (b w : Nat) (blk : Bool) : Bool :=
  bif small b w then !(t6MoverLoses b w blk)
  else optNz (lk (stones b w) (canonKey b w blk))

/-- 판의 점 n 의 상태 (n >= 16 이면 빈 점으로 친다). -/
def cellAt (B : Board) (n : Nat) : Cell := if h : n < 16 then B ⟨n, h⟩ else Cell.empty

/-- 점 0..n-1 가운데 상태가 c 인 점의 마스크. -/
def maskOf (B : Board) (c : Cell) : Nat → Nat
  | 0 => 0
  | n+1 => bif decide (cellAt B n = c) then maskOf B c n .|. bit n else maskOf B c n

def isBlack : Color → Bool
  | .black => true
  | .white => false

/-- 사양의 판 위의 값 함수: 판 B 에서 c 가 둘 차례일 때 c 가 이기면 true. -/
def evalBoardWith (lk : Nat → Nat → Option Nat) (B : Board) (c : Color) : Bool :=
  evalMask lk (maskOf B Cell.black 16) (maskOf B Cell.white 16) (isBlack c)

theorem col_isBlack (c : Color) : col (isBlack c) = c := by cases c <;> rfl

theorem isBlack_opp (c : Color) : isBlack c.opp = !isBlack c := by cases c <;> rfl

theorem testBit_maskOf (B : Board) (c : Cell) :
    ∀ n i, (maskOf B c n).testBit i = decide (i < n ∧ cellAt B i = c)
  | 0, i => by simp [maskOf]
  | n+1, i => by
    unfold maskOf
    by_cases hc : cellAt B n = c
    · simp only [hc, decide_true, cond_t, raw_or, Nat.testBit_or, testBit_maskOf B c n i, testBit_bit]
      by_cases hin : n = i
      · subst hin; simp [hc]
      · have : i < n + 1 ↔ i < n := by omega
        simp [hin, this]
    · simp only [hc, decide_false, cond_f, testBit_maskOf B c n i]
      by_cases hin : n = i
      · subst hin; simp [hc]
      · have : i < n + 1 ↔ i < n := by omega
        simp [this]

theorem maskOf_lt (B : Board) (c : Cell) : maskOf B c 16 < 65536 := by
  apply lt_65536_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp; omega

/-- 마스크에서 만든 판에서 마스크를 되찾는다. -/
theorem maskOf_toBoard {b w : Nat} (h : OkM b w) :
    maskOf (toBoard b w) Cell.black 16 = b ∧ maskOf (toBoard b w) Cell.white 16 = w := by
  constructor
  · apply eq_of_testBit16 (maskOf_lt _ _) h.hb
    intro i hi
    rw [testBit_maskOf]
    have : cellAt (toBoard b w) i = toBoard b w ⟨i, hi⟩ := by simp [cellAt, hi]
    rw [this]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, hc⟩ => toBoard_black.1 hc, fun hb => ⟨hi, toBoard_black.2 hb⟩⟩
  · apply eq_of_testBit16 (maskOf_lt _ _) h.hw
    intro i hi
    rw [testBit_maskOf]
    have : cellAt (toBoard b w) i = toBoard b w ⟨i, hi⟩ := by simp [cellAt, hi]
    rw [this]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨_, hc⟩ => (toBoard_white h.disj).1 hc, fun hb => ⟨hi, (toBoard_white h.disj).2 hb⟩⟩

/-- 판이 같으면 마스크도 같다. -/
theorem toBoard_inj {b w b' w' : Nat} (h : OkM b w) (h' : OkM b' w') (e : toBoard b w = toBoard b' w') :
    b = b' ∧ w = w' := by
  have h1 := maskOf_toBoard h
  have h2 := maskOf_toBoard h'
  rw [e] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem evalBoardWith_toBoard (lk : Nat → Nat → Option Nat) {b w : Nat} (h : OkM b w) (c : Color) :
    evalBoardWith lk (toBoard b w) c = evalMask lk b w (isBlack c) := by
  have h1 := (maskOf_toBoard h).1
  have h2 := (maskOf_toBoard h).2
  unfold evalBoardWith
  exact (congrArg (fun x => evalMask lk x (maskOf (toBoard b w) Cell.white 16) (isBlack c)) h1).trans
    (congrArg (fun y => evalMask lk b y (isBlack c)) h2)

theorem childKey_eq (b w : Nat) (blk : Bool) (q : Nat) :
    childKey b w blk q = canonKey (putM b w blk q).1 (putM b w blk q).2 (!blk) := by
  cases blk <;> simp only [childKey, putM, cond_t, cond_f, raw_or, Bool.not_true, Bool.not_false]

theorem childSmall_eq (b w : Nat) (blk : Bool) (q : Nat) :
    childSmall b w blk q = small (putM b w blk q).1 (putM b w blk q).2 := by
  cases blk <;> simp only [childSmall, putM, cond_t, cond_f, raw_or]

end NoGo4
