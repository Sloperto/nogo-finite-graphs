/-
Strong4.P.E0_001 -- 엔트리 샤드 E0_001 (rank 0, 1개: 승 0 / 패 1) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E0_01
import Strong4.Dir.E1
namespace Strong4
open NoGo4

theorem PE0_001 : E0_001.all (entryCheck 0 (Dir.find ED1) (Dir.find Dir.empty)) = true := by decide +kernel

end Strong4
