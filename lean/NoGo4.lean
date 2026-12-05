/-
NoGo4 -- Lean 4 formalisation behind the weak and the strong solution of 4x4 NoGo: specification and soundness theorems.

  NoGo4.Spec       specification: board, groups and liberties, Valid, Legal, Wins / Loses, emptyBoard, WeakSolution4x4
  NoGo4.Basic      bitmask representation (the functions computed by the kernel)
  NoGo4.Bits / Graph / Bridge    bitmask functions = specification   (valid_iff, legalAt_iff, legalMask_iff)
  NoGo4.Symmetry   D8 invariance                                     (d8_wins_iff)
  NoGo4.T52 / T52Sound           the T5.2 evaluator and its soundness   (t52MirrorWins_sound)
  NoGo4.StepSound  one-ply composition theorems                      (step_sound, node_of_edges, root_of_edges)
  NoGo4.T6 / Loops / T6Static / T6Game / T6Bits / T6Sound
                   the T6 evaluator and its soundness                (t6MoverLoses_sound, t6MoverWins_sound)
  NoGo4.Cert       wrappers for certificate nodes                    (node_of_t6, edge_of_t6, node_of_edges')
  NoGo4.Smoke      smoke test
  NoGo4.Audit      types and axioms of the key theorems (#check, #print axioms)

This root imports the modules used by the weak solution.  The modules of the strong solution
(NoGo4.StrongSpec, D8Canon, StrongTable, StrongSound, StrongCert) are imported by Strong4.
-/
import NoGo4.Audit
