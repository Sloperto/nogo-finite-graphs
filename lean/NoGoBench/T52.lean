/-
NoGoBench.T52 -- T5.2 (1인 도달): sigma = 180도 회전 (sigma p = 15 - p).  Stage 0 프로토타입.

sigma-반대칭 유효판 P (흑 차례) 에서 흉내 도달 집합 M(P) 의 어떤 판에도 흉내 단수(MA)인 흑 합법수가 없으면
백이 흉내로 이긴다.  verify_weak4.t52_mirror_wins(bm, wm, "rot180") 과 같은 판정.

상태는 흑 마스크 b 하나로 정해진다 (w = sigma b).  상태 집합은 b 를 번호로 하는 2^16 비트 Nat.
돌 수로 층이 나뉘므로 층별로 전개한다 (방문 집합이 필요 없다).
-/
import NoGoBench.Basic
namespace NoGo

/-- sigma = 180도 회전의 상: 비트 p -> 비트 15 - p. -/
def rev16 (x : Nat) : Nat :=
  let a := ((x .&. 0x5555) .<<. 1) .|. ((x .>>. 1) .&. 0x5555)
  let b := ((a .&. 0x3333) .<<. 2) .|. ((a .>>. 2) .&. 0x3333)
  let c := ((b .&. 0x0F0F) .<<. 4) .|. ((b .>>. 4) .&. 0x0F0F)
  ((c .&. 0x00FF) .<<. 8) .|. (c .>>. 8)

/-- 실패 표지: 상태 집합(2^16 비트 미만)보다 큰 값. -/
def FAIL : Nat := Nat.pow 2 65536

/-- 상태 b 의 전개.  점 0..q-1 의 흑 합법수마다
      * MA (놓은 돌의 군의 활로가 정확히 sigma q 하나) 이면 FAIL,
      * 흉내 응수 sigma q 가 불법이면 FAIL (T5.1 위반; 검증기는 여기서 예외를 낸다),
      * 아니면 자식 상태 (b 에 q 를 더한 것) 를 집합에 넣는다. -/
def expandState (b : Nat) : Nat → Nat
  | 0 => 0
  | q+1 =>
    let w := rev16 b
    let bit := 1 .<<. q
    bif nz ((b .|. w) .&. bit) then expandState b q else
      let b2 := b .|. bit
      bif valid b2 w then
        let sq := 1 .<<. Nat.sub 15 q
        bif Nat.beq (nbr (grow 16 b2 bit) .&. (0xFFFF .^. (b2 .|. w))) sq then FAIL
        else bif valid b2 (w .|. sq) then expandState b q .|. (1 .<<. b2) else FAIL
      else expandState b q

/-- 한 층 F 의 모든 상태를 전개한 결과 (다음 층, 또는 FAIL 이상).  연료가 모자라면 FAIL. -/
def expandAll : Nat → Nat → Nat
  | 0, F => bif Nat.beq F 0 then 0 else FAIL
  | f+1, F =>
    bif Nat.beq F 0 then 0 else
      let s := hiBit F 16 0
      expandState s 16 .|. expandAll f (F .^. (1 .<<. s))

def mirrorLevels : Nat → Nat → Bool
  | 0, F => Nat.beq F 0
  | f+1, F =>
    bif Nat.beq F 0 then true else
      let nx := expandAll 2048 F
      bif Nat.ble FAIL nx then false else mirrorLevels f nx

/-- T5.2 (rot180): 돌 수가 같고, w = sigma b 이고, 유효하고, M(P) 에 MA 가 없다. -/
def t52MirrorWins (b w : Nat) : Bool :=
  bif Nat.beq (pc16 b) (pc16 w) then
    bif Nat.beq (rev16 b) w then
      bif valid b w then mirrorLevels 9 (1 .<<. b) else false
    else false
  else false

end NoGo
