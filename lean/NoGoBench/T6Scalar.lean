/-
NoGoBench.T6Scalar -- T6 평가기의 두 번째 표현: 패턴을 하나씩 순회하는 직접 구현 (비교용).  Stage 0 프로토타입.

verify_weak4.t6_mover_loses 의 그림자 형태 (L_k = V_k minus dL_{k-1}, L_0 = V_0) 를 그대로 옮긴 것이다.
패턴은 검증기와 같이 (M, O) = (선수 돌, 상대 돌) 이고, L_k 는 번호 M + 256 * O 의 비트 집합이다.
비트 병렬 표현(NoGoBench.T6) 보다 사양에 가깝지만 커널 리덕션 단계 수가 훨씬 많다.
-/
import NoGoBench.T6
namespace NoGo

/-- {0..7} 의 크기 k 부분집합 전부 (비트마스크, 오름차순).  gen 스크립트가 만든 상수 표. -/
def subs8 : Nat → List Nat
  | 0 => [0]
  | 1 => [1, 2, 4, 8, 16, 32, 64, 128]
  | 2 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192]
  | 3 => [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224]
  | 4 => [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240]
  | 5 => [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248]
  | 6 => [63, 95, 111, 119, 123, 125, 126, 159, 175, 183, 187, 189, 190, 207, 215, 219, 221, 222, 231, 235, 237, 238, 243, 245, 246, 249, 250, 252]
  | 7 => [127, 191, 223, 239, 247, 251, 253, 254]
  | 8 => [255]
  | _ => []

/-- 모든 기록이 W 와 만난다. -/
def hitS (W : Nat) : List Nat → Bool
  | [] => true
  | r :: rs => bif nz (r .&. W) then hitS W rs else false

/-- X 의 S-이웃 합집합 (꼭짓점 0..v-1 의 행만). -/
def nbrS (S X : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => bif tb X v then nbrS S X v .|. row S v else nbrS S X v

def closeS (S C : Nat) : Nat → Nat → Nat
  | 0, X => X
  | f+1, X =>
    let Y := X .|. (C .&. nbrS S X 8)
    bif Nat.beq Y X then X else closeS S C f Y

/-- (V2): C 의 모든 성분이 T 와 만나거나 U 에 S-이웃을 가진다. -/
def v2S (S T C U : Nat) : Bool :=
  Nat.beq (closeS S C 8 ((C .&. T) .|. (C .&. nbrS S U 8))) C

/-- 정리 V: 두 색 모두 (V1) 과 (V2). -/
def theoremV (sg : Sig) (full CB CW : Nat) : Bool :=
  let U := full .^. (CB .|. CW)
  bif hitS (CB .|. U) sg.rB then
    bif v2S sg.sB sg.tB CB U then
      bif hitS (CW .|. U) sg.rW then v2S sg.sW sg.tW CW U else false
    else false
  else false

/-- 선수가 빈 점 0..v-1 가운데 한 곳에 두어 L 의 패턴 (O, M + v) 로 갈 수 있는가. -/
def canEnter (L M O free : Nat) : Nat → Bool
  | 0 => false
  | v+1 =>
    bif tb free v then
      bif tb L (Nat.add O (Nat.mul 256 (M .|. (1 .<<. v)))) then true else canEnter L M O free v
    else canEnter L M O free v

/-- 한 M 에 대해 O 를 순회하며 L_k 의 원소를 모은다. -/
def levelO (sg : Sig) (full : Nat) (blk first : Bool) (L M : Nat) : List Nat → Nat
  | [] => 0
  | O :: os =>
    let rest := levelO sg full blk first L M os
    bif Nat.beq (O .&. M) 0 then
      bif Nat.ble O full then
        bif (bif blk then theoremV sg full M O else theoremV sg full O M) then
          bif (bif first then false else canEnter L M O (full .^. (M .|. O)) 8) then rest
          else rest .|. (1 .<<. Nat.add M (Nat.mul 256 O))
        else rest
      else rest
    else rest

def levelM (sg : Sig) (full : Nat) (blk first : Bool) (L : Nat) (os : List Nat) : List Nat → Nat
  | [] => 0
  | M :: ms =>
    bif Nat.ble M full then levelO sg full blk first L M os .|. levelM sg full blk first L os ms
    else levelM sg full blk first L os ms

/-- k = 0, 1, ..., n 순서로 L_k 를 계산한다.  연료 = 남은 수준 수, d = n - k, blk = 수준 k 의 선수가 흑. -/
def levelsS (sg : Sig) (full : Nat) : Nat → Nat → Bool → Bool → Nat → Nat
  | 0, _, _, _, L => L
  | f+1, d, blk, first, L =>
    let a := Nat.div d 2
    let Lk := levelM sg full blk first L (subs8 (Nat.sub d a)) (subs8 a)
    bif Nat.beq d 0 then Lk else levelsS sg full f (Nat.sub d 1) (not blk) false Lk

/-- 스칼라 표현의 T6: |A| <= 8 이고 선수가 진다. -/
def t6MoverLosesS (b w : Nat) (blackToMove : Bool) : Bool :=
  let sg := signature b w
  let n := sg.n
  bif Nat.ble n 8 then
    -- 수준 0 (d = n) 의 선수: n 이 짝수면 루트의 선수와 같다
    let blk0 := bif Nat.beq (Nat.mod n 2) 0 then blackToMove else not blackToMove
    tb (levelsS sg (Nat.sub (1 .<<. n) 1) (Nat.add n 1) n blk0 true 0) 0
  else false

end NoGo
