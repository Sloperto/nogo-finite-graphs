/-
Strong4Gate.E6Table -- 보조 게이트의 조회 구조.  gen_strong4_gate.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4Gate.E6Data
import Strong4Gate.E6L7
import Strong4Gate.E6C_01
import Strong4Gate.E6C_02
import Strong4Gate.E6C_03
namespace Strong4Gate
open NoGo4

def gC7Dir : Dir :=
  (.split (.shard gE6C_01) 21245992 (.split (.shard gE6C_02) 21268498 (.shard gE6C_03)))

def gE6E : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, .shard gE6, gC7Dir]
def gE6L : List Dir := [Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, Dir.empty, .shard gE6L7]

end Strong4Gate
