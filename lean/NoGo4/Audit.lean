/-
NoGo4.Audit -- types (#check) and axiom dependencies (#print axioms) of the key theorems.
They are printed to the build log as they are.
-/
import NoGo4.Smoke
open NoGo4

-- 1. Equivalence with the specification
#check @valid_iff
#check @legalAt_iff
#check @legalMask_iff
#check @testBit_legalMask
-- 2. D8
#check @d8_wins_iff
-- 3. T5.2
#check @t52MirrorWins_sound
-- 4. T6
#check @validS_eq
#check @loseS_sound
#check @t6MoverLosesS_sound
#check @t6MoverWinsS_sound
#check @t6MoverLoses_eq
#check @t6MoverWins_eq
#check @t6MoverLoses_sound
#check @t6MoverWins_sound
-- 5. One-ply composition
#check @step_sound
#check @node_of_edges'
#check @edge_of_node
#check @edge_of_t6
#check @node_of_t6
#check @node_of_t52
#check @root_of_edges
#check @Smoke.win_N0037

#print axioms valid_iff
#print axioms legalAt_iff
#print axioms legalMask_iff
#print axioms d8_wins_iff
#print axioms t52MirrorWins_sound
#print axioms validS_eq
#print axioms loseS_sound
#print axioms t6MoverLoses_eq
#print axioms t6MoverWins_eq
#print axioms t6MoverLoses_sound
#print axioms t6MoverWins_sound
#print axioms step_sound
#print axioms node_of_edges'
#print axioms edge_of_node
#print axioms edge_of_t6
#print axioms node_of_t6
#print axioms node_of_t52
#print axioms root_of_edges
#print axioms Smoke.win_N0221
#print axioms Smoke.win_N0037
