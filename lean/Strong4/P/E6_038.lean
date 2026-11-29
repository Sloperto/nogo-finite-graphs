/-
Strong4.P.E6_038 -- 엔트리 샤드 E6_038 (rank 6, 248개: 승 206 / 패 42) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E6_05
import Strong4.Dir.E7
import Strong4.Dir.L7
namespace Strong4
open NoGo4

theorem PE6_038 : E6_038.all (entryCheck 6 (Dir.find ED7) (Dir.find LD7)) = true := by decide +kernel

end Strong4
