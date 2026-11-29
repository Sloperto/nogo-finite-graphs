/-
NoGo4.Smoke -- Stage 1a 스모크 테스트.  gen_smoke.py 가 만든 파일. 손으로 고치지 않는다.

증명서 (certificates/weak4_white_win/certificate.txt) 의 rank 5 전개 노드 N0037 와, 그 응수가 가는
rank 7 단말 노드 전부, 그리고 T5.2 단말 노드 하나를 정리로 옮긴다.
판 위의 조건은 전부 by decide +kernel (순수 커널 계산) 로 닫는다.
-/
import NoGo4.Cert
namespace NoGo4.Smoke
open NoGo4

/-- N0221 (rank 7, T6 단말): 백 10. -/
theorem win_N0221 : WhiteWins 0x0143 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0223 (rank 7, T6 단말): 백 12. -/
theorem win_N0223 : WhiteWins 0x0152 0x0284 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0225 (rank 7, T6 단말): 백 10. -/
theorem win_N0225 : WhiteWins 0x0162 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0258 (rank 7, T6 단말): 백 5. -/
theorem win_N0258 : WhiteWins 0x0542 0x0284 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0377 (rank 7, T6 단말): 백 4. -/
theorem win_N0377 : WhiteWins 0x1142 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0496 (rank 7, T6 단말): 백 13. -/
theorem win_N0496 : WhiteWins 0x1824 0x0412 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0683 (rank 7, T6 단말): 백 4. -/
theorem win_N0683 : WhiteWins 0x2142 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0743 (rank 7, T6 단말): 백 8. -/
theorem win_N0743 : WhiteWins 0x2850 0x0284 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0101 (rank 5, T5.2 단말): 백 15. -/
theorem win_N0101 : WhiteWins 0x0901 0x0090 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0037 (rank 5, 전개 노드): 백 9.  흑의 응수 16개를 하나씩 처리한다. -/
theorem win_N0037 : WhiteWins 0x0142 0x0084 :=
  node_of_edges' (v := 9) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>
    forall16
      (edge_of_node (tb := 0x0143) (tw := 0x0284) (by decide +kernel) win_N0221)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0152) (tw := 0x0284) (by decide +kernel) win_N0223)
      (edge_of_node (tb := 0x0162) (tw := 0x0284) (by decide +kernel) win_N0225)
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_illegal (by decide +kernel))
      (edge_of_node (tb := 0x0542) (tw := 0x0284) (by decide +kernel) win_N0258)
      (edge_of_t6 hq (by decide) (by decide +kernel))
      (edge_of_node (tb := 0x1142) (tw := 0x0284) (by decide +kernel) win_N0377)
      (edge_of_node (tb := 0x2142) (tw := 0x0284) (by decide +kernel) win_N0683)
      (edge_of_node (tb := 0x2850) (tw := 0x0284) (by decide +kernel) win_N0743)
      (edge_of_node (tb := 0x1824) (tw := 0x0412) (by decide +kernel) win_N0496))

end NoGo4.Smoke
