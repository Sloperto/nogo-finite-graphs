/-
Strong4.P.E1_001 -- 엔트리 샤드 E1_001 (rank 1, 3개: 승 3 / 패 0) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E1_01
import Strong4.Dir.E2
namespace Strong4
open NoGo4

theorem PE1_001 : E1_001.all (entryCheck 1 (Dir.find ED2) (Dir.find Dir.empty)) = true := by decide +kernel

end Strong4
