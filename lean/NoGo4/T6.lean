/-
NoGo4.T6 -- T6 평가기: 스칼라 판 (판 좌표) 과 비트 병렬 판 (압축 좌표).   (Stage 1a)

기호
  st     한 색의 돌 마스크,  e = 빈 점 마스크,  A = 활성점 (어느 한 색에게라도 합법인 빈 점) 마스크
  libs p   돌 p 가 속한 군의 활로 집합
  supp v   빈 점 v 의 지지 집합: v 의 격자 이웃과, v 를 활로로 갖는 군의 활로 전부
  패턴     (C_흑, C_백): 활성점 위에 더 놓인 돌.  서로소.

정적 유효성 (한 색: 그 색의 새 돌 C, 상대 색의 새 돌 D)
  (V1) 활로가 전부 활성점인 군 (거짓 군) 마다, 그 활로가 D 로 전부 덮이지 않았다.
  (V2) C 의 모든 돌이 산다.  사는 돌의 집합은 다음으로 닫은 것이다:
         v 가 C 의 돌이고, supp v 에 비활성 빈 점이 있거나 (tOf) supp v 의 활성점 가운데 빈 것이 있다 (씨앗);
         v 가 C 의 돌이고, supp v 의 활성점 가운데 이미 산 돌이 있다 (전파).
  NoGo4.T6Sound 가 "(V1) 이고 (V2)  <->  돌을 더 놓은 판이 유효하다" 를 증명한다.

스칼라 판 (loseS) 은 패턴을 판 마스크 (cb, cw) 로 들고 재귀한다.  사양과 직접 이어진다.
비트 병렬 판 (loseAt) 은 활성점을 0..n-1 로 다시 번호 붙이고 (sel), 패턴 (C_흑, C_백) 을
번호 idx = C_흑 + 256 * C_백 (16비트) 로, 패턴의 집합을 2^16 비트 Nat 하나로 나타낸다.
커널이 계산하는 것은 비트 병렬 판이다.  두 판이 같은 값을 낸다는 것도 NoGo4.T6Sound 가 증명한다.

비트 병렬 판의 함수는 "전체 집합 U" 와 "번호의 k 번째 비트가 1 인 번호의 집합 km k" 를 매개변수로 받는다.
동치 증명을 임의의 (U, km) 에 대해 해서, 증명항에 닫힌 큰 수 (2^65536 - 1 따위) 가 나타나지 않게 한다.
-/
import NoGo4.Basic
namespace NoGo4

/-! ### 반복 -/

def orUpto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => orUpto f k .|. f k

def andUpto (U : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => U
  | k+1 => andUpto U f k .&. f k

def allUpto (g : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => bif g k then allUpto g k else false

/-- F 를 r 번 적용한다. -/
def itn (F : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | r+1, x => itn F r (F x)

/-! ### 활성점과 판 수준 서명 -/

/-- 활성점: 어느 한 색에게라도 합법인 점. -/
def activeMask (b w : Nat) : Nat := legalMask b w true 16 .|. legalMask b w false 16

/-- 돌 p 가 속한 군의 활로 집합. -/
def libs (st e p : Nat) : Nat := nbr (grow 16 st (bit p)) .&. e

/-- 점 v 의 지지 집합. -/
def supp (st e v : Nat) : Nat :=
  nbr (bit v) .|. orUpto (fun p => bif tb st p then (bif tb (libs st e p) v then libs st e p else 0) else 0) 16

/-- supp v 에 비활성 빈 점이 있다 (그 점은 끝까지 비어 있다). -/
def tOf (st e A v : Nat) : Bool := nz ((supp st e v .&. e) .&. (0xFFFF .^. A))

/-- supp v 의 활성점. -/
def sOf (st e A v : Nat) : Nat := supp st e v .&. A

/-- 돌 p 의 군이 거짓 군이다: 활로가 전부 활성점이다. -/
def recFalse (st e A p : Nat) : Bool := Nat.beq (libs st e p .&. (0xFFFF .^. A)) 0

/-! ### 스칼라 판: 정적 유효성 -/

def v1S (st e A D : Nat) : Bool :=
  allUpto (fun p => bif tb st p then
      (bif recFalse st e A p then nz (libs st e p .&. (0xFFFF .^. D)) else true) else true) 16

def seedS (st e A C occ : Nat) : Nat :=
  orUpto (fun v => bif tb C v then
      (bif tOf st e A v then bit v else bif nz (sOf st e A v .&. (0xFFFF .^. occ)) then bit v else 0) else 0) 16

def stepS (st e A C X : Nat) : Nat :=
  X .|. orUpto (fun v => bif tb C v then (bif nz (sOf st e A v .&. X) then bit v else 0) else 0) 16

/-- (V2).  전파 7회: 돌이 8개 이하이면 닫힘에 닿는다. -/
def v2S (st e A C occ : Nat) : Bool := Nat.beq (itn (stepS st e A C) 7 (seedS st e A C occ)) C

def vColS (st e A C D : Nat) : Bool := bif v1S st e A D then v2S st e A C (C .|. D) else false

/-- 패턴 (cb, cw) 의 정적 유효성. -/
def validS (b w A cb cw : Nat) : Bool :=
  bif vColS b (0xFFFF .^. (b .|. w)) A cb cw then vColS w (0xFFFF .^. (b .|. w)) A cw cb else false

/-! ### 스칼라 판: 활성점 위의 미니맥스 -/

/-- 패턴 (cb, cw) 가 유효하고, 거기서 둘 차례인 쪽 (blk 이면 흑) 이 진다.  연료 = 남은 빈 활성점 수. -/
def loseS (b w A : Nat) : Nat → Bool → Nat → Nat → Bool
  | 0, _, cb, cw => validS b w A cb cw
  | f+1, blk, cb, cw =>
    bif validS b w A cb cw then
      allUpto (fun p => bif tb A p then
          (bif tb (cb .|. cw) p then true
           else bif blk then !(loseS b w A f false (cb .|. bit p) cw)
                else !(loseS b w A f true cb (cw .|. bit p))) else true) 16
    else false

/-- 스칼라 T6: 활성점이 8개 이하이고 선수가 진다. -/
def t6MoverLosesS (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    loseS b w (activeMask b w) (cnt (activeMask b w) 16) blk 0 0
  else false

/-- 스칼라 T6: 활성점이 8개 이하이고 선수가 지지 않는다. -/
def t6MoverWinsS (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    !(loseS b w (activeMask b w) (cnt (activeMask b w) 16) blk 0 0)
  else false

/-! ### 비트 병렬 판: 번호 다시 붙이기 -/

/-- 점 0..k-1 가운데 i 번째 (오름차순, 0부터) 활성점.  없으면 0. -/
def sel (A : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => bif tb A k then (bif Nat.beq i (cnt A k) then k else sel A k i) else sel A k i

/-! ### 비트 병렬 판: 정적 유효성 -/

/-- 꼭짓점 v 가 비어 있는 패턴들. -/
def freeM (U : Nat) (km : Nat → Nat) (v : Nat) : Nat := (U .^. km v) .&. (U .^. km (Nat.add 8 v))

/-- (V1) 을 어기는 패턴: 어떤 거짓 군의 활로가 상대 색 (비트 offO..) 돌로 전부 덮였다. -/
def inv1P (U : Nat) (km : Nat → Nat) (st e A offO n : Nat) : Nat :=
  orUpto (fun p => bif tb st p then
      (bif recFalse st e A p then
        andUpto U (fun v => bif tb (libs st e p) (sel A 16 v) then km (Nat.add offO v) else U) n
       else 0) else 0) 16

/-- aliveP r v: 꼭짓점 v 가 이 색 (비트 off..) 의 돌이고, 전파 r 회 안에 사는 패턴들. -/
def aliveP (U : Nat) (km : Nat → Nat) (st e A off n : Nat) : Nat → Nat → Nat
  | 0, v => km (Nat.add off v) .&.
      (bif tOf st e A (sel A 16 v) then U
       else orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u) then freeM U km u else 0) n)
  | r+1, v => aliveP U km st e A off n r v .|.
      (km (Nat.add off v) .&.
        orUpto (fun u => bif tb (sOf st e A (sel A 16 v)) (sel A 16 u)
                         then aliveP U km st e A off n r u else 0) n)

/-- 한 색에 대해 (V1), (V2) 를 만족하는 패턴들. -/
def vColP (U : Nat) (km : Nat → Nat) (st e A off offO n : Nat) : Nat :=
  (U .^. inv1P U km st e A offO n) .&.
    andUpto U (fun v => (U .^. km (Nat.add off v)) .|. aliveP U km st e A off n 7 v) n

/-- 정적으로 유효한 패턴들. -/
def validP (U : Nat) (km : Nat → Nat) (b w A n : Nat) : Nat :=
  vColP U km b (0xFFFF .^. (b .|. w)) A 0 8 n .&. vColP U km w (0xFFFF .^. (b .|. w)) A 8 0 n

/-! ### 비트 병렬 판: 수준별 계산 -/

def offOf (blk : Bool) : Nat := bif blk then 0 else 8

/-- R 의 패턴에서 off 쪽 색이 빈 꼭짓점에 한 점을 더 놓아 얻는 패턴 전체. -/
def reachNext (U : Nat) (km : Nat → Nat) (R off n : Nat) : Nat :=
  orUpto (fun v => (R .&. freeM U km v) .<<. Nat.pow 2 (Nat.add off v)) n

/-- off 쪽 색의 돌 하나를 빼서 얻는 패턴들 (= 한 수로 L 에 들어갈 수 있는 패턴들). -/
def shadow (km : Nat → Nat) (L off n : Nat) : Nat :=
  orUpto (fun v => (L .&. km (Nat.add off v)) .>>. Nat.pow 2 (Nat.add off v)) n

/-- R 의 패턴 가운데, 유효하고 둘 차례인 쪽 (blk 이면 흑) 이 지는 것들.  연료 = 남은 빈 꼭짓점 수. -/
def loseAt (U : Nat) (km : Nat → Nat) (VALID n : Nat) : Nat → Bool → Nat → Nat
  | 0, _, R => VALID .&. R
  | f+1, blk, R =>
    (VALID .&. R) .&.
      (U .^. shadow km (loseAt U km VALID n f (!blk) (reachNext U km R (offOf blk) n)) (offOf blk) n)

/-- 루트 패턴 (빈 패턴, 번호 0) 이 패배 집합에 속하는가. -/
def rootP (U : Nat) (km : Nat → Nat) (b w A n : Nat) (blk : Bool) : Bool :=
  tb (loseAt U km (validP U km b w A n) n n blk 1) 0

/-! ### 상수 -/

/-- 번호 0..2^m-1 전체의 집합. -/
def allBelow (m : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.pow 2 m)) 1

/-- 번호 0..2^m-1 가운데 k 번째 비트가 1 인 것들.  (배증 구성) -/
def kmB (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => bif Nat.beq m k then allBelow m .<<. Nat.pow 2 m
           else kmB k m .|. (kmB k m .<<. Nat.pow 2 m)

/-- 모든 16비트 번호의 집합.  정교화기가 펼치지 않도록 irreducible (커널은 그대로 계산한다). -/
@[irreducible] def U16 : Nat := allBelow 16

/-- 16비트 번호 가운데 k 번째 비트가 1 인 것들. -/
@[irreducible] def Km (k : Nat) : Nat := kmB k 16

/-! ### T6 (커널이 계산하는 판) -/

/-- T6: 활성점이 8개 이하이고 선수가 진다. -/
def t6MoverLoses (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    rootP U16 Km b w (activeMask b w) (cnt (activeMask b w) 16) blk
  else false

/-- T6: 활성점이 8개 이하이고 선수가 지지 않는다 (유효한 판에서는 선수가 이긴다). -/
def t6MoverWins (b w : Nat) (blk : Bool) : Bool :=
  bif Nat.ble (cnt (activeMask b w) 16) 8 then
    !(rootP U16 Km b w (activeMask b w) (cnt (activeMask b w) 16) blk)
  else false

end NoGo4
