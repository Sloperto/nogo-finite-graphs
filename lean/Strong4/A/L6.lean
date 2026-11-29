/-
Strong4.A.L6 -- 돌 6개 T6 단말 샤드 1개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.L6
import Strong4.P.L6_001
namespace Strong4
open NoGo4

theorem AL6 : LD6.AllP (fun t => t.all leafCheck = true) :=
  (allP_shard PL6_001)

end Strong4
