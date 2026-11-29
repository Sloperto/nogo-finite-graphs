/-
NoGo4.StrongSpec -- 4x4 NoGo 강해결의 사양.   (Stage 2a)

이 파일은 NoGo4.Spec 만 불러온다.  비트마스크, rank, T6, D8, 증명서 같은 개념은 여기 없다.
강해결 정리의 뜻은 NoGo4.Spec 과 이 파일만 읽으면 정해진다.

  Reachable B c           : 빈 판 (흑 차례) 에서 합법수만 두어 판 B, 둘 차례 c 에 이른다.
  StrongValueCorrect val  : 도달 가능한 모든 국면에서 val 이 승패를 옳게 말한다
                            (val B c = true 이면 둘 차례인 c 가 이기고, false 이면 진다).

"값 함수가 존재한다" 꼴 (∃ val, ...) 은 쓰지 않는다: 고전 논리에서는 증명서 없이도 성립하기 때문이다.
Stage 2 의 최종 정리는 구체적인 계산 가능 함수 evalBoard 에 대한 StrongValueCorrect evalBoard 다.
-/
import NoGo4.Spec
namespace NoGo4

/-- 도달 가능한 국면: 빈 판에서 흑부터 번갈아 합법수만 둔다. -/
inductive Reachable : Board → Color → Prop where
  | init : Reachable emptyBoard Color.black
  | step {B : Board} {c : Color} {p : Pt} : Reachable B c → Legal B c p → Reachable (place B c p) c.opp

/-- 값 함수 val 이 도달 가능한 모든 국면에서 옳다. -/
def StrongValueCorrect (val : Board → Color → Bool) : Prop :=
  ∀ B c, Reachable B c → (val B c = true → Wins B c) ∧ (val B c = false → Loses B c)

end NoGo4
