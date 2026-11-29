/-
NoGo4.Spec -- 4x4 NoGo 의 규칙 사양.   (Stage 1a)

이 파일은 다른 파일을 하나도 불러오지 않는다.  비트마스크, T6, T5.2, D8, 증명서 같은 개념은 여기 없다.
최종 정리의 뜻은 이 파일만 읽으면 정해진다.

규칙 (NoGo): 두 사람이 번갈아 빈 점에 자기 돌을 하나씩 놓는다.  놓은 뒤의 판에서 활로(인접한 빈 점)가
없는 군이 하나라도 생기는 수는 둘 수 없다 (따냄도 자살도 금지).  패스는 없다.  둘 곳이 없는 쪽이 진다.
-/
namespace NoGo4

/-- 4x4 판의 점.  번호 p 의 행은 p / 4, 열은 p % 4 다. -/
abbrev Pt := Fin 16

/-- 점의 상태. -/
inductive Cell where
  | empty
  | black
  | white
  deriving DecidableEq

/-- 돌의 색 (= 대국자). -/
inductive Color where
  | black
  | white
  deriving DecidableEq

/-- 상대 색. -/
def Color.opp : Color → Color
  | .black => .white
  | .white => .black

/-- 그 색의 돌이 놓인 점의 상태. -/
def Color.stone : Color → Cell
  | .black => .black
  | .white => .white

/-- 판: 점마다 상태 하나. -/
abbrev Board := Pt → Cell

/-- 4-이웃: 같은 행에서 번호가 1 차이 나거나 (좌우), 번호가 4 차이 난다 (상하). -/
def Adj (p q : Pt) : Prop :=
  (p.val / 4 = q.val / 4 ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨ p.val + 4 = q.val ∨ q.val + 4 = p.val

/-- p 에서 출발해, p 와 상태가 같은 점만 이웃으로 밟아 q 에 닿는다.  (p 가 돌이면: q 는 p 와 같은 군의 돌) -/
inductive Conn (B : Board) : Pt → Pt → Prop where
  | refl (p : Pt) : Conn B p p
  | step {p q r : Pt} : Conn B p q → Adj q r → B r = B p → Conn B p r

/-- p 가 속한 군에 활로가 있다: 군의 어떤 돌 q 에 이웃한 빈 점 r 이 있다. -/
def HasLiberty (B : Board) (p : Pt) : Prop :=
  ∃ q r, Conn B p q ∧ Adj q r ∧ B r = Cell.empty

/-- 유효한 판: 모든 돌이 활로 있는 군에 속한다. -/
def Valid (B : Board) : Prop :=
  ∀ p, B p ≠ Cell.empty → HasLiberty B p

/-- 점 p 에 색 c 의 돌을 놓은 판. -/
def place (B : Board) (c : Color) (p : Pt) : Board :=
  fun q => if q = p then c.stone else B q

/-- 합법수: p 가 비어 있고, 돌을 놓은 판이 유효하다. -/
def Legal (B : Board) (c : Color) (p : Pt) : Prop :=
  B p = Cell.empty ∧ Valid (place B c p)

mutual
  /-- `Wins B c`: 판 B 에서 c 가 둘 차례일 때 c 가 이긴다 (어떤 합법수를 두면 상대가 진다). -/
  inductive Wins : Board → Color → Prop where
    | intro {B : Board} {c : Color} (p : Pt) : Legal B c p → Loses (place B c p) c.opp → Wins B c
  /-- `Loses B c`: 판 B 에서 c 가 둘 차례일 때 c 가 진다 (어느 합법수를 두어도 상대가 이긴다).
      합법수가 없으면 진다. -/
  inductive Loses : Board → Color → Prop where
    | intro {B : Board} {c : Color} : (∀ p, Legal B c p → Wins (place B c p) c.opp) → Loses B c
end

/-- 빈 판. -/
def emptyBoard : Board := fun _ => Cell.empty

/-- 흑이 둘 차례인 판 B 에서 흑이 진다 (= 흑의 모든 합법수에 대해 백이 이긴다). -/
def BlackLoses (B : Board) : Prop := Loses B Color.black

/-- Stage 1 의 최종 목표: 4x4 빈 판에서 먼저 두는 흑이 진다. -/
def WeakSolution4x4 : Prop := BlackLoses emptyBoard

end NoGo4
