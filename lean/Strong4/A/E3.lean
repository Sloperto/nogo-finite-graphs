/-
Strong4.A.E3 -- rank 3 엔트리 샤드 1개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.E3
import Strong4.P.E3_001
namespace Strong4
open NoGo4

theorem AE3 : ED3.AllP (fun t => t.all (entryCheck 3 (Dir.find ED4) (Dir.find Dir.empty)) = true) :=
  (allP_shard PE3_001)

end Strong4
