/-
NoGo4.Basic -- 4x4 판의 비트마스크 표현: 유효성, 합법수, D8 상.   (Stage 1a)

점 p = 4 * 행 + 열 (0..15).  돌 집합은 16비트 Nat 마스크, 판은 (흑 마스크 b, 백 마스크 w).
여기 있는 함수는 Stage 1b 에서 커널이 직접 계산한다 (by decide +kernel).
그래서 커널이 GMP 로 가속하는 Nat 연산을 직접 부르고, 재귀는 전부 구조적이다.
사양과의 동치는 NoGo4.Bridge 에서 증명한다.
-/
namespace NoGo4

scoped infixl:60 " .&. "  => Nat.land
scoped infixl:55 " .|. "  => Nat.lor
scoped infixl:58 " .^. "  => Nat.xor
scoped infixl:65 " .<<. " => Nat.shiftLeft
scoped infixl:65 " .>>. " => Nat.shiftRight

/-- 비트 검사: x 의 i 번째 비트가 1 인가. -/
def tb (x i : Nat) : Bool := Nat.beq ((x .>>. i) .&. 1) 1

/-- x 가 0 이 아니다. -/
def nz (x : Nat) : Bool := Nat.ble 1 x

/-- 점 p 의 마스크. -/
def bit (p : Nat) : Nat := 1 .<<. p

/-- 점 0..k-1 가운데 x 에 속하는 것의 수. -/
def cnt (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bif tb x k then Nat.succ (cnt x k) else cnt x k

/-- 점 집합 x 의 격자 이웃 전체. -/
def nbr (x : Nat) : Nat :=
  (((x .&. 0xEEEE) .>>. 1) .|. ((x .&. 0x7777) .<<. 1)) .|. ((x .>>. 4) .|. ((x .<<. 4) .&. 0xFFFF))

/-- x 를 st 안에서 이웃으로 넓혀 가며 닫는다 (연료 f 회 이내; 16 이면 충분). -/
def grow : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, st, x => bif Nat.beq (x .|. (nbr x .&. st)) x then x else grow f st (x .|. (nbr x .&. st))

/-- st 의 모든 돌이 빈점 집합 e 에 활로를 가진 군에 속한다. -/
def alive (st e : Nat) : Bool := Nat.beq (grow 16 st (st .&. nbr e)) st

/-- 유효한 판: 두 색의 모든 군에 활로가 있다. -/
def valid (b w : Nat) : Bool :=
  bif alive b (0xFFFF .^. (b .|. w)) then alive w (0xFFFF .^. (b .|. w)) else false

/-- 마스크가 판을 나타낸다: 16비트 안에 있고, 겹치지 않고, 유효하다. -/
def okBoard (b w : Nat) : Bool :=
  bif Nat.ble b 0xFFFF then
    bif Nat.ble w 0xFFFF then
      bif Nat.beq (b .&. w) 0 then valid b w else false
    else false
  else false

/-- 점 p 가 비어 있고, 거기에 (black 이면 흑, 아니면 백) 돌을 놓은 판이 유효하다. -/
def legalAt (b w : Nat) (black : Bool) (p : Nat) : Bool :=
  bif nz ((b .|. w) .&. bit p) then false
  else bif black then valid (b .|. bit p) w else valid b (w .|. bit p)

/-- 점 0..k-1 가운데 합법수의 마스크.  legalMask b w black 16 이 합법수 전체다. -/
def legalMask (b w : Nat) (black : Bool) : Nat → Nat
  | 0 => 0
  | p+1 => bif legalAt b w black p then legalMask b w black p .|. bit p else legalMask b w black p

/-! ### D8 대칭 -/

/-- 상하 반사: 행 r -> 3 - r. -/
def flipV (x : Nat) : Nat :=
  (((x .&. 0x000F) .<<. 12) .|. ((x .&. 0x00F0) .<<. 4)) .|. (((x .>>. 4) .&. 0x00F0) .|. ((x .>>. 12) .&. 0x000F))

/-- 좌우 반사: 열 c -> 3 - c. -/
def flipH (x : Nat) : Nat :=
  (((x .&. 0x1111) .<<. 3) .|. ((x .&. 0x2222) .<<. 1)) .|. (((x .>>. 1) .&. 0x2222) .|. ((x .>>. 3) .&. 0x1111))

/-- 대각 반사: (r, c) -> (c, r).  점 4r + c 가 3 (c - r) 칸 움직인다. -/
def transp (x : Nat) : Nat :=
  ((x .&. 0x8421) .|. (((x .&. 0x0842) .<<. 3) .|. ((x .>>. 3) .&. 0x0842)))
  .|. ((((x .&. 0x0084) .<<. 6) .|. ((x .>>. 6) .&. 0x0084)) .|. (((x .&. 0x0008) .<<. 9) .|. ((x .>>. 9) .&. 0x0008)))

/-- 180도 회전: 점 p -> 15 - p.  (flipV 와 flipH 의 합성) -/
def rev16 (x : Nat) : Nat := flipH (flipV x)

/-- (b, w) 의 D8 상 여덟 개 가운데 (b', w') 가 있다. -/
def d8Match (b w b' w' : Nat) : Bool :=
  let same (x y : Nat) : Bool := bif Nat.beq x b' then Nat.beq y w' else false
  bif same b w then true else
  bif same (flipV b) (flipV w) then true else
  bif same (flipH b) (flipH w) then true else
  bif same (rev16 b) (rev16 w) then true else
  bif same (transp b) (transp w) then true else
  bif same (flipV (transp b)) (flipV (transp w)) then true else
  bif same (flipH (transp b)) (flipH (transp w)) then true else
  same (rev16 (transp b)) (rev16 (transp w))

end NoGo4
