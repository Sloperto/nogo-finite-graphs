/-
Strong4.P.E7_085 -- 엔트리 샤드 E7_085 (rank 7, 249개: 승 159 / 패 90) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E7_11
import Strong4.Dir.L8
namespace Strong4
open NoGo4

theorem PE7_085 : E7_085.all (entryCheck 7 (Dir.find Dir.empty) (Dir.find LD8)) = true := by decide +kernel

end Strong4
