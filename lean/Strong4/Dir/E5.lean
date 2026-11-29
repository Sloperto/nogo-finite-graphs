/-
Strong4.Dir.E5 -- 디렉터리: rank 5 엔트리 샤드 22개, 항목 5378개.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E5_01
import Strong4.D.E5_02
import Strong4.D.E5_03
namespace Strong4
open NoGo4

def ED5 : Dir :=
  (.split (.split (.split (.split (.shard E5_001) 213632 (.shard E5_002)) 332048 (.split (.shard E5_003) 393608 (.split (.shard E5_004) 595200 (.shard E5_005)))) 1310824 (.split (.split (.shard E5_006) 1328640 (.split (.shard E5_007) 1577600 (.shard E5_008))) 2163212 (.split (.shard E5_009) 2230401 (.split (.shard E5_010) 2266112 (.shard E5_011))))) 2375683 (.split (.split (.split (.shard E5_012) 2624016 (.shard E5_013)) 2670656 (.split (.shard E5_014) 5259524 (.split (.shard E5_015) 6299780 (.shard E5_016)))) 9474560 (.split (.split (.shard E5_017) 17302208 (.split (.shard E5_018) 17334464 (.shard E5_019))) 20980226 (.split (.shard E5_020) 25166882 (.split (.shard E5_021) 34084866 (.shard E5_022))))))

end Strong4
