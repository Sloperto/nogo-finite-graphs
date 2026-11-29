/-
Strong4.P.E2_001 -- 엔트리 샤드 E2_001 (rank 2, 33개: 승 30 / 패 3) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E2_01
import Strong4.Dir.E3
namespace Strong4
open NoGo4

theorem PE2_001 : E2_001.all (entryCheck 2 (Dir.find ED3) (Dir.find Dir.empty)) = true := by decide +kernel

end Strong4
