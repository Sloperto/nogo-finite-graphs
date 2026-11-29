/-
Strong4.A.E2 -- rank 2 엔트리 샤드 1개의 검사를 디렉터리 모양대로 모은다.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.Lemmas
import Strong4.Dir.E2
import Strong4.P.E2_001
namespace Strong4
open NoGo4

theorem AE2 : ED2.AllP (fun t => t.all (entryCheck 2 (Dir.find ED3) (Dir.find Dir.empty)) = true) :=
  (allP_shard PE2_001)

end Strong4
