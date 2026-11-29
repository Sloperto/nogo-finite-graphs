/-
NoGo4.T6Sound -- T6 평가기의 건전성.   (Stage 1a)

두 단계를 잇는다.
  1단계 (NoGo4.T6Static, NoGo4.T6Game): 스칼라 T6 는 사양의 Wins / Loses 에 대해 건전하다.
      정적 유효성 정리  validS_eq           : validS b w A cb cw = valid (b ||| cb) (w ||| cw)
      8활성점 규칙      loseS_sound         : 활성점 위의 미니맥스가 사양의 승패와 일치한다
      결론              t6MoverLosesS_sound, t6MoverWinsS_sound
  2단계 (NoGo4.T6Bits): 비트 병렬 T6 (커널이 계산하는 판) 는 스칼라 T6 와 같은 값을 낸다.
      t6MoverLoses_eq, t6MoverWins_eq

가정 okBoard b w = true 는 "(b, w) 가 16비트 마스크이고, 겹치지 않고, 유효한 판" 이다 (okBoard_iff).
-/
import NoGo4.T6Bits
namespace NoGo4

/-- T6 의 건전성 (선수 패): 유효한 판 (b, w) 에서 평가기가 참이면 둘 차례인 쪽 (blk 이면 흑) 이 진다. -/
theorem t6MoverLoses_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverLoses b w blk = true) : Loses (toBoard b w) (col blk) :=
  t6MoverLosesS_sound hok (by rw [← t6MoverLoses_eq]; exact h)

/-- T6 의 건전성 (선수 승): 유효한 판 (b, w) 에서 평가기가 참이면 둘 차례인 쪽 (blk 이면 흑) 이 이긴다. -/
theorem t6MoverWins_sound {b w : Nat} {blk : Bool} (hok : okBoard b w = true)
    (h : t6MoverWins b w blk = true) : Wins (toBoard b w) (col blk) :=
  t6MoverWinsS_sound hok (by rw [← t6MoverWins_eq]; exact h)

/-- 같은 정리를 사양의 Valid 로 적은 꼴. -/
theorem t6MoverLoses_sound' {b w : Nat} {blk : Bool} (hM : OkM b w) (hv : Valid (toBoard b w))
    (h : t6MoverLoses b w blk = true) : Loses (toBoard b w) (col blk) :=
  t6MoverLoses_sound (okBoard_iff.2 ⟨hM, (valid_iff hM).2 hv⟩) h

theorem t6MoverWins_sound' {b w : Nat} {blk : Bool} (hM : OkM b w) (hv : Valid (toBoard b w))
    (h : t6MoverWins b w blk = true) : Wins (toBoard b w) (col blk) :=
  t6MoverWins_sound (okBoard_iff.2 ⟨hM, (valid_iff hM).2 hv⟩) h

end NoGo4
