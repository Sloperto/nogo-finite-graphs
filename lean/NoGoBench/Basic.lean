/-
NoGoBench.Basic -- 4x4 판 표현, 유효성, 합법수, D8 정규화.  (Lean 형식 검증 Stage 0 프로토타입)

표현
  * 점 p = 4*r + c  (r = 행 0..3, c = 열 0..3; a1 = 0, d4 = 15).  verify_weak4.py 와 같은 번호.
  * 돌 집합은 16비트 Nat 비트마스크.  판 = (흑 마스크 b, 백 마스크 w).

커널 평가를 위한 설계 규칙
  * 연산은 커널이 GMP 로 가속하는 Nat.land / lor / xor / shiftLeft / shiftRight / beq / ble /
    add / sub / mul / div / pow 를 직접 부른다.  타입클래스 표기(HAnd 등)는 커널에서
    인스턴스를 여러 번 펼쳐야 하므로 쓰지 않는다.
  * 재귀는 전부 구조적 재귀(연료 Nat 또는 List)다.  WF 재귀는 커널에서 줄어들지 않는다.
  * 분기는 Bool 위의 bif (cond) 로만 한다.
  * 모든 함수는 증명이 붙지 않은 순수 함수다.  Stage 1 에서 사양과의 동치를 붙일 수 있다.
-/
namespace NoGo

scoped infixl:60 " .&. "  => Nat.land
scoped infixl:55 " .|. "  => Nat.lor
scoped infixl:58 " .^. "  => Nat.xor
scoped infixl:65 " .<<. " => Nat.shiftLeft
scoped infixl:65 " .>>. " => Nat.shiftRight

/-- 비트 검사: x 의 i 번째 비트가 1 인가. -/
def tb (x i : Nat) : Bool := Nat.beq ((x .>>. i) .&. 1) 1

/-- x 가 0 이 아니다. -/
def nz (x : Nat) : Bool := Nat.ble 1 x

def nmin (a b : Nat) : Nat := bif Nat.ble a b then a else b

/-- x 의 최상위 비트 번호.  x 가 0 이 아니고 2^(2^k) 미만일 때 hiBit x k 0 으로 부른다 (이진 탐색 k 단계).
    Nat.log2 는 Lean 4.35 커널에서 가속되지 않아 큰 수에서 매우 느리다 (STAGE0_BUDGET.md 참조). -/
def hiBit (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j+1, acc =>
    let a := Nat.add acc (Nat.pow 2 j)
    bif nz (x .>>. a) then hiBit x j a else hiBit x j acc

/-- 16비트 마스크의 원소 수. -/
def pc16 (x : Nat) : Nat :=
  let a := Nat.sub x ((x .>>. 1) .&. 0x5555)
  let b := Nat.add (a .&. 0x3333) ((a .>>. 2) .&. 0x3333)
  let c := (Nat.add b (b .>>. 4)) .&. 0x0F0F
  (Nat.add c (c .>>. 8)) .&. 0x1F

/-- 점 집합 x 의 격자 이웃 전체 (x 자신과 겹칠 수 있다). -/
def nbr (x : Nat) : Nat :=
  (((x .&. 0xEEEE) .>>. 1) .|. ((x .&. 0x7777) .<<. 1)) .|. ((x .>>. 4) .|. ((x .<<. 4) .&. 0xFFFF))

/-- x 를 st 안에서 이웃으로 넓혀 가며 닫는다 (연료 f 회 이내; 16 이면 충분). -/
def grow : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, st, x =>
    let y := x .|. (nbr x .&. st)
    bif Nat.beq y x then x else grow f st y

/-- st 의 모든 군이 빈점 집합 e 에 활로를 가진다. -/
def alive (st e : Nat) : Bool := Nat.beq (grow 16 st (st .&. nbr e)) st

/-- 유효한 판: 두 색의 모든 군에 활로가 있다.  (verify_weak4.valid) -/
def valid (b w : Nat) : Bool :=
  let e := 0xFFFF .^. (b .|. w)
  bif alive b e then alive w e else false

/-- 점 p 가 비어 있고, 거기에 (black 이면 흑, 아니면 백) 돌을 놓은 판이 유효하다. -/
def legalAt (b w : Nat) (black : Bool) (p : Nat) : Bool :=
  let bit := 1 .<<. p
  bif nz ((b .|. w) .&. bit) then false
  else bif black then valid (b .|. bit) w else valid b (w .|. bit)

/-- 점 0..p-1 가운데 합법수의 마스크.  legalMask b w black 16 = 합법수 전체.  (verify_weak4.legal_moves) -/
def legalMask (b w : Nat) (black : Bool) : Nat → Nat
  | 0 => 0
  | p+1 => bif legalAt b w black p then legalMask b w black p .|. (1 .<<. p) else legalMask b w black p

/-! ### D8 대칭과 정규화 -/

/-- 상하 반사: 행 r -> 3 - r. -/
def flipV (x : Nat) : Nat :=
  (((x .&. 0x000F) .<<. 12) .|. ((x .&. 0x00F0) .<<. 4)) .|. (((x .>>. 4) .&. 0x00F0) .|. (x .>>. 12))

/-- 좌우 반사: 열 c -> 3 - c. -/
def flipH (x : Nat) : Nat :=
  let y := ((x .&. 0x5555) .<<. 1) .|. ((x .>>. 1) .&. 0x5555)
  ((y .&. 0x3333) .<<. 2) .|. ((y .>>. 2) .&. 0x3333)

/-- 대각 반사: (r, c) -> (c, r). -/
def transp (x : Nat) : Nat :=
  let t := (x .^. (x .>>. 3)) .&. 0x0A0A
  let y := (x .^. t) .^. (t .<<. 3)
  let u := (y .^. (y .>>. 6)) .&. 0x00CC
  (y .^. u) .^. (u .<<. 6)

/-- 비트 p 를 비트 2p 로 옮긴다 (16비트 -> 32비트). -/
def spread (x : Nat) : Nat :=
  let a := (x .|. (x .<<. 8)) .&. 0x00FF00FF
  let b := (a .|. (a .<<. 4)) .&. 0x0F0F0F0F
  let c := (b .|. (b .<<. 2)) .&. 0x33333333
  (c .|. (c .<<. 1)) .&. 0x55555555

/-- 판의 4진 열쇠: 점 p 의 자리수가 빈점 0 / 흑 1 / 백 2.
    verify_weak4.canonical 의 3진 부호와 자리수가 같으므로 크기 순서가 같다. -/
def key (b w : Nat) : Nat := Nat.add (spread b) (spread w .<<. 1)

/-- D8 궤도에서 가장 작은 열쇠 (= 정규형의 열쇠). -/
def canonKey (b w : Nat) : Nat :=
  let bt := transp b
  let wt := transp w
  nmin (nmin (nmin (key b w) (key (flipV b) (flipV w)))
             (nmin (key (flipH b) (flipH w)) (key (flipH (flipV b)) (flipH (flipV w)))))
       (nmin (nmin (key bt wt) (key (flipV bt) (flipV wt)))
             (nmin (key (flipH bt) (flipH wt)) (key (flipH (flipV bt)) (flipH (flipV wt)))))

/-- 정규형인가. -/
def isCanon (b w : Nat) : Bool := Nat.beq (canonKey b w) (key b w)

end NoGo
