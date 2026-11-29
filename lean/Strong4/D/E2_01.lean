/-
Strong4.D.E2_01 -- 자료 묶음: 샤드 1개 (E2_001 .. E2_001).
gen_strong4.py 가 만든 파일. 손으로 고치지 않는다.
-/
import NoGo4.StrongCert
namespace Strong4
open NoGo4

/-- 샤드 E2_001: 33개, 열쇠 4295032834 .. 4297097216. -/
def E2_001 : Tr :=
  (.node
    (.node
      (.node
        (.node (.node (.node .leaf 4295032834 7 .leaf) 4295032836 6 .leaf) 4295032840 6 (.node .leaf 4295032864 3 .leaf)) 4295032896 4
        (.node (.node .leaf 4295032960 3 .leaf) 4295033856 4 (.node .leaf 4295034880 3 .leaf))) 4295065600 0
      (.node
        (.node (.node .leaf 4295098369 3 .leaf) 4295098372 1 (.node .leaf 4295098376 1 .leaf)) 4295098384 3
        (.node (.node .leaf 4295098400 1 .leaf) 4295098432 4 (.node .leaf 4295098496 1 .leaf)))) 4295098624 1
    (.node
      (.node
        (.node (.node (.node .leaf 4295098880 1 .leaf) 4295099392 4 .leaf) 4295100416 1 (.node .leaf 4295102464 1 .leaf)) 4295106560 1
        (.node (.node .leaf 4295114752 0 .leaf) 4295131136 3 (.node .leaf 4297064449 3 .leaf))) 4297064450 5
      (.node
        (.node (.node .leaf 4297064452 1 .leaf) 4297064456 5 (.node .leaf 4297064512 1 .leaf)) 4297064576 3
        (.node (.node .leaf 4297065472 0 .leaf) 4297066496 3 (.node .leaf 4297097216 10 .leaf)))))

end Strong4
