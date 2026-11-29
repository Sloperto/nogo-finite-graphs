/-
NoGo4.Cert -- 증명서 노드를 정리로 옮기는 데 쓰는 래퍼 (T6 단말 포함).   (Stage 1a)

Stage 1b 는 노드마다 정리 하나 (win_Nxxxx : WhiteWins b w) 를 만든다.
  T6 단말     : node_of_t6
  T5.2 단말   : node_of_t52                      (NoGo4.StepSound)
  전개 노드   : node_of_edges' + forall16, 응수마다 edge_of_node / edge_of_t6 / edge_illegal
  루트        : root_of_edges                    (NoGo4.StepSound)
판 위의 조건은 모두 Bool 등식이므로 by decide +kernel 로 닫는다.
-/
import NoGo4.T6Sound
import NoGo4.StepSound
namespace NoGo4

/-- 백의 수 v 가 합법이면 그 뒤의 마스크도 유효한 판이다. -/
theorem okBoard_after {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) : okBoard b (w ||| bit v) = true :=
  okBoard_iff.2 ⟨(okBoard_iff.1 hok).1.put false hv (legalAt_empty hleg), legalAt_valid hleg⟩

/-- T6 단말 노드: 백의 수 v 직후의 판 (흑 차례) 에서 T6 가 흑의 패배를 판정한다. -/
theorem node_of_t6 {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true) (h : t6MoverLoses b (w ||| bit v) true = true) :
    WhiteWins b w :=
  node_of_loses hok hv hleg (t6MoverLoses_sound (okBoard_after hok hv hleg) h)

/-- T6 로 닫히는 응수: 흑의 응수 q 뒤의 판 (백 차례) 에서 T6 가 백의 승리를 판정한다. -/
theorem edge_of_t6 {qb qw q : Nat} (hokq : okBoard qb qw = true) (hq : q < 16)
    (h : t6MoverWins (qb ||| bit q) qw false = true) : EdgeOK qb qw q := by
  intro hleg
  have hok1 : okBoard (qb ||| bit q) qw = true :=
    okBoard_iff.2 ⟨(okBoard_iff.1 hokq).1.put true hq (legalAt_empty hleg), legalAt_valid hleg⟩
  exact t6MoverWins_sound hok1 h

/-- 전개 노드 (응수 쪽에서 백의 수 직후의 판이 유효하다는 사실을 쓸 수 있는 꼴). -/
theorem node_of_edges' {b w v : Nat} (hok : okBoard b w = true) (hv : v < 16)
    (hleg : legalAt b w false v = true)
    (hall : okBoard b (w ||| bit v) = true → ∀ q, q < 16 → EdgeOK b (w ||| bit v) q) :
    WhiteWins b w :=
  node_of_edges hok hv hleg (hall (okBoard_after hok hv hleg))

end NoGo4
