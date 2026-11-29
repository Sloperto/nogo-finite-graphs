/-
Strong4.P.E7_175 -- 엔트리 샤드 E7_175 (rank 7, 249개: 승 190 / 패 59) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E7_22
import Strong4.Dir.L8
namespace Strong4
open NoGo4

theorem PE7_175 : E7_175.all (entryCheck 7 (Dir.find Dir.empty) (Dir.find LD8)) = true := by decide +kernel

end Strong4
