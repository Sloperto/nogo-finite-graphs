/-
Strong4.A.E4 -- rank 4 엔트리 샤드 6개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.E4
import Strong4.P.E4_001
import Strong4.P.E4_002
import Strong4.P.E4_003
import Strong4.P.E4_004
import Strong4.P.E4_005
import Strong4.P.E4_006
namespace Strong4
open NoGo4

theorem AE4 : ED4.AllP (fun t => t.all (entryCheck 4 (Dir.find ED5) (Dir.find Dir.empty)) = true) :=
  (allP_split (allP_split (allP_shard PE4_001) (allP_split (allP_shard PE4_002) (allP_shard PE4_003))) (allP_split (allP_shard PE4_004) (allP_split (allP_shard PE4_005) (allP_shard PE4_006))))

end Strong4
