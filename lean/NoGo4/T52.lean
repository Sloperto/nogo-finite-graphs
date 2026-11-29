/-
NoGo4.T52 -- T5.2 (1인 도달) 평가기: sigma = 180도 회전 (점 p -> 15 - p).   (Stage 1a)

sigma-반대칭 판 (w = rev16 b, 흑 차례) 에서 백이 흉내로 이기는지를 판정한다.
상태는 흑 마스크 b 하나로 정해진다 (백 = rev16 b).  상태 집합은 b 를 번호로 하는 2^16 비트 Nat 이고,
돌 수로 층이 나뉘므로 층별로 전개한다.  상태마다 흑의 모든 합법수 q 에 대해
  * 흉내 단수 (놓은 돌의 군의 활로가 정확히 sigma q 하나) 가 아니고,
  * 백의 흉내 응수 sigma q 가 합법임을
직접 확인한다.  건전성은 NoGo4.T52Sound 에서 증명한다.
-/
import NoGo4.Basic
namespace NoGo4

/-- 실패 표지: 상태 집합 (2^16 비트 미만) 보다 큰 값.
    정교화기가 2^65536 을 펼치려 들지 않도록 irreducible 로 둔다 (커널은 그대로 계산한다). -/
@[irreducible] def FAIL : Nat := Nat.pow 2 65536

/-- x 의 최상위 비트 번호 (x < 2^(2^k) 일 때 hiBit x k 0).  이진 탐색 k 단계.
    Nat.log2 는 Lean 4.35 커널에서 가속되지 않는다. -/
def hiBit (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | j+1, acc =>
    bif nz (x .>>. Nat.add acc (Nat.pow 2 j)) then hiBit x j (Nat.add acc (Nat.pow 2 j)) else hiBit x j acc

/-- 흉내 단수: 흑이 q 에 둔 뒤 그 돌의 군의 활로가 정확히 sigma q = 15 - q 하나다. -/
def isMA (b q : Nat) : Bool :=
  Nat.beq (nbr (grow 16 (b .|. bit q) (bit q)) .&. (0xFFFF .^. ((b .|. bit q) .|. rev16 b))) (bit (Nat.sub 15 q))

/-- 상태 b 의 전개: 점 0..k-1 의 흑 합법수를 본다.  결과는 자식 상태의 집합이거나 fl 이상.
    실패 표지 fl 은 매개변수다: 건전성 보조정리를 임의의 fl 에 대해 증명해서, 증명항에
    닫힌 큰 수 (FAIL) 가 나타나지 않게 한다.  (커널은 자유변수가 섞인 정의 동치 검사에서
    Nat.pow 2 65536 을 GMP 로 계산하지 않고 구조적으로 펼친다.) -/
def expandState (fl b : Nat) : Nat → Nat
  | 0 => 0
  | q+1 =>
    bif nz ((b .|. rev16 b) .&. bit q) then expandState fl b q else
      bif valid (b .|. bit q) (rev16 b) then
        bif isMA b q then fl
        else bif valid (b .|. bit q) (rev16 b .|. bit (Nat.sub 15 q)) then
          expandState fl b q .|. bit (b .|. bit q)
        else fl
      else expandState fl b q

/-- 한 층 F 의 모든 상태를 전개한 결과 (다음 층, 또는 fl 이상).  연료가 모자라면 fl. -/
def expandAll (fl : Nat) : Nat → Nat → Nat
  | 0, F => bif Nat.beq F 0 then 0 else fl
  | f+1, F =>
    bif Nat.beq F 0 then 0 else
      expandState fl (hiBit F 16 0) 16 .|. expandAll fl f (F .^. bit (hiBit F 16 0))

/-- 층별 전개.  n 은 한 층을 전개하는 연료다. -/
def mirrorLevels (fl n : Nat) : Nat → Nat → Bool
  | 0, F => Nat.beq F 0
  | f+1, F =>
    bif Nat.beq F 0 then true else
      bif Nat.ble fl (expandAll fl n F) then false else mirrorLevels fl n f (expandAll fl n F)

/-- T5.2 (rot180): (b, w) 가 유효한 판이고, w = rev16 b 이고, 흉내 도달 집합 전체에서 흉내가 통한다. -/
def t52MirrorWins (b w : Nat) : Bool :=
  bif okBoard b w then
    bif Nat.beq (rev16 b) w then mirrorLevels FAIL 2048 9 (bit b) else false
  else false

end NoGo4
