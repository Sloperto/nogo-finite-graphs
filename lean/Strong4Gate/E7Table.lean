/-
Strong4Gate.E7Table -- 게이트 2 의 조회 구조.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.E7Data
import Strong4Gate.E7L_01
import Strong4Gate.E7L_02
import Strong4Gate.E7L_03
import Strong4Gate.E7L_04
import Strong4Gate.E7L_05
import Strong4Gate.E7L_06
import Strong4Gate.E7L_07
namespace Strong4Gate
open NoGo4

def gL8Dir : Dir :=
  (.split (.split (.shard gE7L_01) 4316356617 (.split (.shard gE7L_02) 4317271042 (.shard gE7L_03))) 4324610081 (.split (.split (.shard gE7L_04) 4349773954 (.shard gE7L_05)) 4383328896 (.split (.shard gE7L_06) 4479819794 (.shard gE7L_07))))

/-- 엔트리 표: rank 7 에 이 버킷 하나. -/
def gE : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, .shard gE7]
/-- 단말 표: rank 8 에 위의 디렉터리. -/
def gL : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, gL8Dir]

end Strong4Gate
