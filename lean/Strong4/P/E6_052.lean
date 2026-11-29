/-
Strong4.P.E6_052 -- 엔트리 샤드 E6_052 (rank 6, 248개: 승 181 / 패 67) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E6_07
import Strong4.Dir.E7
import Strong4.Dir.L7
namespace Strong4
open NoGo4

theorem PE6_052 : E6_052.all (entryCheck 6 (Dir.find ED7) (Dir.find LD7)) = true := by decide +kernel

end Strong4
