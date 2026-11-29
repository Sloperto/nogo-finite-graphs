/-
NoGoBench.Node -- 약해결 증명서의 백 결정 노드에 대한 1-ply 검사.  Stage 0 프로토타입.

verify_weak4.py 의 검사 2 (전개 노드) 가운데 판 위에서 하는 일:
  판, rank, 차례의 정합 / 유효성 / D8 정규형 / 백 수의 합법성 /
  흑 합법 응수 전체 = 증명서에 적힌 응수 전체 / 각 응수 뒤의 판이 (D8 아래) 대상 노드의 판.
T6 로 닫히는 응수는 여기서 평가하지 않고 마스크로만 받는다 (그 비용은 T6 단말 벤치마크가 잰다).
-/
import NoGoBench.Basic
namespace NoGo

/-- 응수 간선: 흑이 q 에 두면 판이 (tb, tw) 인 노드로 간다 (D8 아래). -/
structure Edge where
  q  : Nat
  tb : Nat
  tw : Nat

def edgeMask : List Edge → Nat
  | [] => 0
  | e :: es => (1 .<<. e.q) .|. edgeMask es

def edgesOk (qb qw : Nat) : List Edge → Bool
  | [] => true
  | e :: es =>
    bif Nat.beq (canonKey (qb .|. (1 .<<. e.q)) qw) (key e.tb e.tw) then edgesOk qb qw es else false

/-- 전개 노드의 1-ply 검사.  (bm, wm) = 노드의 판 (백 차례), r = rank, v = 백 수,
    t6mask = T6 로 닫힌다고 적힌 흑 응수들, edges = 노드로 가는 흑 응수들. -/
def nodeCheck (bm wm r v t6mask : Nat) (edges : List Edge) : Bool :=
  let qw := wm .|. (1 .<<. v)
  let em := edgeMask edges
  Nat.beq (bm .&. wm) 0
  && Nat.beq (pc16 (bm .|. wm)) r
  && Nat.beq (pc16 bm) (Nat.add (pc16 wm) 1)
  && valid bm wm
  && isCanon bm wm
  && legalAt bm wm false v
  && Nat.beq (legalMask bm qw true 16) (em .|. t6mask)
  && Nat.beq (em .&. t6mask) 0
  && edgesOk bm qw edges

end NoGo
