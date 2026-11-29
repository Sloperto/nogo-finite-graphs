/-
Strong4.P.E5_003 -- 엔트리 샤드 E5_003 (rank 5, 245개: 승 158 / 패 87) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E5_01
import Strong4.Dir.E6
import Strong4.Dir.L6
namespace Strong4
open NoGo4

theorem PE5_003 : E5_003.all (entryCheck 5 (Dir.find ED6) (Dir.find LD6)) = true := by decide +kernel

end Strong4
