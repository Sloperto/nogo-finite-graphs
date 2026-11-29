/-
Strong4.Dir.L7 -- 디렉터리: 돌 7개 T6 단말 샤드 5개, 항목 1283개.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.L7_01
namespace Strong4
open NoGo4

def LD7 : Dir :=
  (.split (.split (.shard L7_001) 3414530 (.shard L7_002)) 17176065 (.split (.shard L7_003) 25299524 (.split (.shard L7_004) 84148329 (.shard L7_005))))

end Strong4
