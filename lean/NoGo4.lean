/-
NoGo4 -- NoGo 4x4 약해결의 Lean 4 형식 검증 (Stage 1a: 사양과 건전성 정리).

  NoGo4.Spec       사양: 판, 군과 활로, Valid, Legal, Wins / Loses, emptyBoard, WeakSolution4x4
  NoGo4.Basic      비트마스크 표현 (커널이 계산하는 함수)
  NoGo4.Bits / Graph / Bridge    비트마스크 함수 = 사양   (valid_iff, legalAt_iff, legalMask_iff)
  NoGo4.Symmetry   D8 불변성                            (d8_wins_iff)
  NoGo4.T52 / T52Sound           T5.2 평가기와 건전성   (t52MirrorWins_sound)
  NoGo4.StepSound  1-ply 조합 정리                      (step_sound, node_of_edges, root_of_edges)
  NoGo4.T6 / Loops / T6Static / T6Game / T6Bits / T6Sound
                   T6 평가기와 건전성                   (t6MoverLoses_sound, t6MoverWins_sound)
  NoGo4.Cert       증명서 노드용 래퍼                   (node_of_t6, edge_of_t6, node_of_edges')
  NoGo4.Smoke      스모크 테스트 (gen_smoke.py 가 만든다)
  NoGo4.Audit      핵심 정리의 타입과 공리 (#check, #print axioms)
-/
import NoGo4.Audit
