/-
NoGo4.Smoke -- smoke test.  Generated once by a development script (gen_smoke.py, archived at tag v1.0-artifacts).  Do not edit by hand.

It turns into theorems the rank-5 expanded node N0037 of the certificate (certificates/weak4_white_win/certificate.txt),
all rank-7 terminal nodes its replies lead to, and one T5.2 terminal node.
All conditions on the board are closed by decide +kernel (pure kernel computation).
-/
import NoGo4.Cert
namespace NoGo4.Smoke
open NoGo4

/-- N0221 (rank 7, T6 terminal): White 10. -/
theorem win_N0221 : WhiteWins 0x0143 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0223 (rank 7, T6 terminal): White 12. -/
theorem win_N0223 : WhiteWins 0x0152 0x0284 :=
  node_of_t6 (v := 12) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0225 (rank 7, T6 terminal): White 10. -/
theorem win_N0225 : WhiteWins 0x0162 0x0284 :=
  node_of_t6 (v := 10) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0258 (rank 7, T6 terminal): White 5. -/
theorem win_N0258 : WhiteWins 0x0542 0x0284 :=
  node_of_t6 (v := 5) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0377 (rank 7, T6 terminal): White 4. -/
theorem win_N0377 : WhiteWins 0x1142 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0496 (rank 7, T6 terminal): White 13. -/
theorem win_N0496 : WhiteWins 0x1824 0x0412 :=
  node_of_t6 (v := 13) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0683 (rank 7, T6 terminal): White 4. -/
theorem win_N0683 : WhiteWins 0x2142 0x0284 :=
  node_of_t6 (v := 4) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0743 (rank 7, T6 terminal): White 8. -/
theorem win_N0743 : WhiteWins 0x2850 0x0284 :=
  node_of_t6 (v := 8) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0101 (rank 5, T5.2 terminal): White 15. -/
theorem win_N0101 : WhiteWins 0x0901 0x0090 :=
  node_of_t52 (v := 15) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- N0037 (rank 5, expanded node): White 9.  The 16 Black replies are settled one by one. -/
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
