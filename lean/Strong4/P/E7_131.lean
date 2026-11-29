/-
Strong4.P.E7_131 -- 엔트리 샤드 E7_131 (rank 7, 249개: 승 149 / 패 100) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E7_17
import Strong4.Dir.L8
namespace Strong4
open NoGo4

theorem PE7_131 : E7_131.all (entryCheck 7 (Dir.find Dir.empty) (Dir.find LD8)) = true := by decide +kernel

end Strong4
