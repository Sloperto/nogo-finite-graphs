/-
Strong4.P.L6_001 -- T6 단말 샤드 L6_001 (돌 6개, 1개: 선수 승 1 / 패 0).  단말마다 정리 하나.
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import Strong4.D.L6_01
namespace Strong4
open NoGo4

namespace QL6_001
theorem t000 : leafCheck 4298375362 1 = true := by decide +kernel
end QL6_001

theorem PL6_001 : L6_001.all leafCheck = true :=
  (Tr.all_node QL6_001.t000 Tr.all_leaf Tr.all_leaf)

end Strong4
