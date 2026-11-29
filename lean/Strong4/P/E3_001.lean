/-
Strong4.P.E3_001 -- 엔트리 샤드 E3_001 (rank 3, 218개: 승 111 / 패 107) 의 값 인증과 도달 닫힘.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.E3_01
import Strong4.Dir.E4
namespace Strong4
open NoGo4

theorem PE3_001 : E3_001.all (entryCheck 3 (Dir.find ED4) (Dir.find Dir.empty)) = true := by decide +kernel

end Strong4
