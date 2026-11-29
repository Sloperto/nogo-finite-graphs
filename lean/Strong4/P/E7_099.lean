/-
Strong4.P.E7_099 -- 엔트리 샤드 E7_099 (rank 7, 249개: 승 146 / 패 103) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E7_13
import Strong4.Dir.L8
namespace Strong4
open NoGo4

theorem PE7_099 : E7_099.all (entryCheck 7 (Dir.find Dir.empty) (Dir.find LD8)) = true := by decide +kernel

end Strong4
