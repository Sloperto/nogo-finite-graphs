/-
Strong4.P.E4_004 -- 엔트리 샤드 E4_004 (rank 4, 233개: 승 204 / 패 29) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E4_01
import Strong4.Dir.E5
namespace Strong4
open NoGo4

theorem PE4_004 : E4_004.all (entryCheck 4 (Dir.find ED5) (Dir.find Dir.empty)) = true := by decide +kernel

end Strong4
