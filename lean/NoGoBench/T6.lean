/-
NoGoBench.T6 -- 서명 Sigma8+ 와 T6 평가기 (비트 병렬 표현).  Stage 0 프로토타입.

1. signature b w : 판 -> Sigma8+.  활성점을 0..n-1 로 다시 번호 붙인다 (verify_weak4.signature 와 같은 자료).
2. validSet      : 정적 유효성 (V1) and (V2) 를 만족하는 패턴 전체의 집합.
3. loseAt        : L_k = V_k minus dL_{k-1}  (L_0 = V_0) 를 깊이별로 계산.
4. t6MoverLoses  : |A| <= 8 이고 루트 패턴 (empty, empty) 가 L_n 에 속한다 (선수 패).

패턴 집합의 표현 (비트 병렬)
  패턴은 (C_흑, C_백), 둘 다 {0..7} 의 부분집합이고 서로소.  번호 idx = C_흑 + 256 * C_백 (16비트).
  패턴의 집합은 2^16 비트짜리 Nat 하나다.  "v 가 C_흑 에 속한다" 같은 조건은 상수 마스크 Km i 와의 AND,
  "v 에 돌을 놓는다 / 뺀다"는 2^i 칸 시프트다.  그래서 한 단말의 계산 전체가 8 KB 짜리 Nat 에 대한
  수천 번의 GMP 연산으로 끝나고, 커널이 패턴을 하나씩 순회하지 않는다.

  verify_weak4.t6_mover_loses 는 패턴을 (M, O) = (선수 돌, 상대 돌) 로 적는다.  여기서는 색으로 적는다.
  깊이 d (놓인 돌 수) 의 선수가 흑이면 (C_흑, C_백) = (M, O), 백이면 (O, M) 이다.
-/
import NoGoBench.Basic
namespace NoGo

/-- 서명 Sigma8+ (선수는 따로 받는다).  sB / sW 는 지지 그래프 S_c 의 i 번째 행이 비트 8i..8i+7 에 있다. -/
structure Sig where
  n  : Nat
  sB : Nat
  sW : Nat
  tB : Nat
  tW : Nat
  rB : List Nat
  rW : List Nat

/-! ### 판 -> 서명 -/

/-- 색 st 의 각 군의 활로 집합 (군마다 하나). -/
def groupLibs (st e : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, rest =>
    bif Nat.beq rest 0 then [] else
      let g := grow 16 st (1 .<<. hiBit rest 4 0)
      (nbr g .&. e) :: groupLibs st e f (rest .^. g)

/-- 참 군(활로가 고정점 Z 와 만나는 군)의 활로 합집합. -/
def trueLibs (Z : Nat) : List Nat → Nat
  | [] => 0
  | l :: ls => bif nz (l .&. Z) then l .|. trueLibs Z ls else trueLibs Z ls

/-- 거짓 기록: 활로가 Z 와 만나지 않는 군의 활로 집합. -/
def falseRecs (Z : Nat) : List Nat → List Nat
  | [] => []
  | l :: ls => bif nz (l .&. Z) then falseRecs Z ls else l :: falseRecs Z ls

/-- p 를 포함하는 기록들의 합집합. -/
def suppRow (p : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => bif tb r p then r .|. suppRow p rs else suppRow p rs

/-- 판 좌표에서 S_c 의 p 행: 활성 이웃과, p 를 포함하는 거짓 기록의 다른 점들. -/
def rowBoard (A : Nat) (recs : List Nat) (p : Nat) : Nat :=
  ((nbr (1 .<<. p) .&. A) .|. suppRow p recs) .&. (0xFFFF .^. (1 .<<. p))

/-- A 의 점들을 오름차순으로 0.. 에 다시 번호 붙여 m 을 옮긴다.  loc A m 16 0 으로 부른다. -/
def loc (A m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | p+1, acc => bif tb A p then loc A m p ((acc .<<. 1) .|. ((m .>>. p) .&. 1)) else loc A m p acc

def packRows (A : Nat) (recs : List Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | p+1, acc =>
    bif tb A p then packRows A recs p ((acc .<<. 8) .|. loc A (rowBoard A recs p) 16 0)
    else packRows A recs p acc

/-- 크기 4 이하의 기록만 남기고 번호를 옮긴다. -/
def smallLoc (A : Nat) : List Nat → List Nat
  | [] => []
  | r :: rs => bif Nat.ble (pc16 r) 4 then loc A r 16 0 :: smallLoc A rs else smallLoc A rs

def signature (b w : Nat) : Sig :=
  let e := 0xFFFF .^. (b .|. w)
  let A := legalMask b w true 16 .|. legalMask b w false 16
  let Z := e .^. A
  let touch := A .&. nbr Z
  let lb := groupLibs b e 16 b
  let lw := groupLibs w e 16 w
  let fb := falseRecs Z lb
  let fw := falseRecs Z lw
  { n  := pc16 A
    sB := packRows A fb 16 0
    sW := packRows A fw 16 0
    tB := loc A (touch .|. (trueLibs Z lb .&. A)) 16 0
    tW := loc A (touch .|. (trueLibs Z lw .&. A)) 16 0
    rB := smallLoc A fb
    rW := smallLoc A fw }

/-! ### 패턴 집합의 상수 마스크 -/

/-- 모든 16비트 번호의 집합. -/
def U16 : Nat := Nat.sub (Nat.pow 2 65536) 1

/-- 번호의 i 번째 비트가 0 인 것들. -/
def NKm (i : Nat) : Nat := Nat.div U16 (Nat.add (Nat.pow 2 (Nat.pow 2 i)) 1)

/-- 번호의 i 번째 비트가 1 인 것들.  (i < 8: 꼭짓점 i 가 C_흑,  i >= 8: 꼭짓점 i - 8 이 C_백) -/
def Km (i : Nat) : Nat := NKm i .<<. Nat.pow 2 i

/-- 꼭짓점 v 가 비어 있는 패턴들. -/
def freeM (v : Nat) : Nat := NKm v .&. NKm (Nat.add 8 v)

def orUpto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | v+1 => orUpto f v .|. f v

/-! ### 정적 유효성 (V1), (V2) -/

/-- 기록 rec 의 모든 점이 off 쪽 색의 돌인 패턴들. -/
def supMask (off rec : Nat) : Nat → Nat
  | 0 => U16
  | v+1 => bif tb rec v then supMask off rec v .&. Km (Nat.add off v) else supMask off rec v

/-- (V1) 을 어기는 패턴: 어떤 기록이 상대 색 돌로 전부 덮였다. -/
def inv1 (offOther : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => supMask offOther r 8 .|. inv1 offOther rs

def row (S v : Nat) : Nat := (S .>>. Nat.mul 8 v) .&. 0xFF

def orSel (rw : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, u => bif tb rw u then a .|. orSel rw as (Nat.add u 1) else orSel rw as (Nat.add u 1)

def orFree (rw : Nat) : Nat → Nat
  | 0 => 0
  | u+1 => bif tb rw u then orFree rw u .|. freeM u else orFree rw u

/-- 씨앗: v 가 C_c 의 돌이고 (v 가 T_c 에 속하거나 v 의 S_c 이웃 가운데 빈 점이 있다) 인 패턴들.
    v = 0..n-1 의 리스트. -/
def seedAlive (S T off n : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | v+1, acc =>
    seedAlive S T off n v ((Km (Nat.add off v) .&. (bif tb T v then U16 else orFree (row S v) n)) :: acc)

/-- 한 번 전파: v 가 C_c 의 돌이고 S_c 이웃 가운데 이미 산 돌이 있으면 v 도 산다. -/
def stepAlive (S off : Nat) (all : List Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, v => (a .|. (Km (Nat.add off v) .&. orSel (row S v) all 0)) :: stepAlive S off all as (Nat.add v 1)

def iterAlive (S off : Nat) : Nat → List Nat → List Nat
  | 0, l => l
  | r+1, l => iterAlive S off r (stepAlive S off l l 0)

/-- (V2): C_c 의 모든 돌이 산다. -/
def v2All (off : Nat) : List Nat → Nat → Nat
  | [], _ => U16
  | a :: as, v => (NKm (Nat.add off v) .|. a) .&. v2All off as (Nat.add v 1)

/-- 정리 V 를 만족하는 패턴들.  각 색의 돌이 4개 이하인 패턴에서 정확하다 (전파 3회, 크기 4 이하 기록). -/
def validSet (sg : Sig) : Nat :=
  let n := sg.n
  let v1 := U16 .^. (inv1 8 sg.rB .|. inv1 0 sg.rW)
  let aB := iterAlive sg.sB 0 3 (seedAlive sg.sB sg.tB 0 n n [])
  let aW := iterAlive sg.sW 8 3 (seedAlive sg.sW sg.tW 8 n n [])
  (v1 .&. v2All 0 aB 0) .&. v2All 8 aW 0

/-! ### 수준별 계산 -/

/-- 깊이 d 의 패턴 전체 R 에서, off 쪽 색이 한 점을 더 놓아 얻는 깊이 d+1 의 패턴 전체. -/
def reachNext (R off n : Nat) : Nat :=
  orUpto (fun v => (R .&. freeM v) .<<. Nat.pow 2 (Nat.add off v)) n

/-- dL: off 쪽 색의 돌 하나를 빼서 얻는 패턴들 (= 한 수로 L 에 들어갈 수 있는 패턴들). -/
def shadow (L off n : Nat) : Nat :=
  orUpto (fun v => (L .&. Km (Nat.add off v)) .>>. Nat.pow 2 (Nat.add off v)) n

/-- 깊이 d 의 패배 집합.  R = 깊이 d 의 패턴 전체 (Pi_k, k = n - d), 연료 = n - d,
    blk = 이 깊이에서 흑이 둘 차례.   L_k = V_k minus dL_{k-1},  L_0 = V_0. -/
def loseAt (VALID n : Nat) : Nat → Bool → Nat → Nat
  | 0, _, R => VALID .&. R
  | f+1, blk, R =>
    let off := bif blk then 0 else 8
    (VALID .&. R) .&. (U16 .^. shadow (loseAt VALID n f (not blk) (reachNext R off n)) off n)

/-- T6 의 루트 판정: 루트 패턴이 L_n 에 속하는가. -/
def rootLoses (sg : Sig) (blackToMove : Bool) : Bool :=
  tb (loseAt (validSet sg) sg.n sg.n blackToMove 1) 0

/-- T6: |A| <= 8 이고 선수가 진다.  (verify_weak4: active_count <= 8 이고 t6_mover_loses) -/
def t6MoverLoses (b w : Nat) (blackToMove : Bool) : Bool :=
  let sg := signature b w
  bif Nat.ble sg.n 8 then rootLoses sg blackToMove else false

/-- |A| <= 8 이고 선수가 지지 않는다 (응수 간선의 T6 단말용). -/
def t6MoverWins (b w : Nat) (blackToMove : Bool) : Bool :=
  let sg := signature b w
  bif Nat.ble sg.n 8 then not (rootLoses sg blackToMove) else false

end NoGo
