/-
Strong4.A.L7 -- 돌 7개 T6 단말 샤드 5개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.L7
import Strong4.P.L7_001
import Strong4.P.L7_002
import Strong4.P.L7_003
import Strong4.P.L7_004
import Strong4.P.L7_005
namespace Strong4
open NoGo4

theorem AL7 : LD7.AllP (fun t => t.all leafCheck = true) :=
  (allP_split (allP_split (allP_shard PL7_001) (allP_shard PL7_002)) (allP_split (allP_shard PL7_003) (allP_split (allP_shard PL7_004) (allP_shard PL7_005))))

end Strong4
