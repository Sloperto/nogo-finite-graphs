/-
Strong4.P.E5_014 -- 엔트리 샤드 E5_014 (rank 5, 244개: 승 165 / 패 79) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E5_02
import Strong4.Dir.E6
import Strong4.Dir.L6
namespace Strong4
open NoGo4

theorem PE5_014 : E5_014.all (entryCheck 5 (Dir.find ED6) (Dir.find LD6)) = true := by decide +kernel

end Strong4
