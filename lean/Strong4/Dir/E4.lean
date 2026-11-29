/-
Strong4.Dir.E4 -- 디렉터리: rank 4 엔트리 샤드 6개, 항목 1397개.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E4_01
namespace Strong4
open NoGo4

def ED4 : Dir :=
  (.split (.split (.shard E4_001) 4295557156 (.split (.shard E4_002) 4296548353 (.shard E4_003))) 4297334800 (.split (.shard E4_004) 4301259280 (.split (.shard E4_005) 4315938856 (.shard E4_006))))

end Strong4
