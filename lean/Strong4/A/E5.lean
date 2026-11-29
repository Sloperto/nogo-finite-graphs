/-
Strong4.A.E5 -- rank 5 엔트리 샤드 22개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.E5
import Strong4.P.E5_001
import Strong4.P.E5_002
import Strong4.P.E5_003
import Strong4.P.E5_004
import Strong4.P.E5_005
import Strong4.P.E5_006
import Strong4.P.E5_007
import Strong4.P.E5_008
import Strong4.P.E5_009
import Strong4.P.E5_010
import Strong4.P.E5_011
import Strong4.P.E5_012
import Strong4.P.E5_013
import Strong4.P.E5_014
import Strong4.P.E5_015
import Strong4.P.E5_016
import Strong4.P.E5_017
import Strong4.P.E5_018
import Strong4.P.E5_019
import Strong4.P.E5_020
import Strong4.P.E5_021
import Strong4.P.E5_022
namespace Strong4
open NoGo4

theorem AE5 : ED5.AllP (fun t => t.all (entryCheck 5 (Dir.find ED6) (Dir.find LD6)) = true) :=
  (allP_split (allP_split (allP_split (allP_split (allP_shard PE5_001) (allP_shard PE5_002)) (allP_split (allP_shard PE5_003) (allP_split (allP_shard PE5_004) (allP_shard PE5_005)))) (allP_split (allP_split (allP_shard PE5_006) (allP_split (allP_shard PE5_007) (allP_shard PE5_008))) (allP_split (allP_shard PE5_009) (allP_split (allP_shard PE5_010) (allP_shard PE5_011))))) (allP_split (allP_split (allP_split (allP_shard PE5_012) (allP_shard PE5_013)) (allP_split (allP_shard PE5_014) (allP_split (allP_shard PE5_015) (allP_shard PE5_016)))) (allP_split (allP_split (allP_shard PE5_017) (allP_split (allP_shard PE5_018) (allP_shard PE5_019))) (allP_split (allP_shard PE5_020) (allP_split (allP_shard PE5_021) (allP_shard PE5_022))))))

end Strong4
