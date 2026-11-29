/-
Strong4.Table -- 강해결의 표와 값 함수.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Dir.E0
import Strong4.Dir.E1
import Strong4.Dir.E2
import Strong4.Dir.E3
import Strong4.Dir.E4
import Strong4.Dir.E5
import Strong4.Dir.E6
import Strong4.Dir.E7
import Strong4.Dir.L6
import Strong4.Dir.L7
import Strong4.Dir.L8
namespace Strong4
open NoGo4

/-- 엔트리 표: rank 0..7 의 디렉터리. -/
def E : List Dir := [ED0, ED1, ED2, ED3, ED4, ED5, ED6, ED7]
/-- T6 단말 표: 돌 수 0..8 의 디렉터리 (돌 6, 7, 8 개만 비어 있지 않다). -/
def L : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, LD6, LD7, LD8]

/-- 4x4 NoGo 의 값 함수: 판 B 에서 c 가 둘 차례일 때 c 가 이기면 true.
    활성점이 8개 이하면 T6, 아니면 표 E 에서 정규형 열쇠로 찾는다.  계산 가능하다. -/
def evalBoard : Board → Color → Bool := evalBoardWith (lookupL E)

end Strong4
