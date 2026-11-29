/-
Test/CrossCheck4.lean -- NoGo4 의 T6 / T5.2 평가기를 파이썬 검증기의 값 (testdata/vectors.txt) 과 대조한다.
컴파일된 실행이다 (커널 평가가 아니다).
  lake env lean --run Test/CrossCheck4.lean testdata/vectors.txt
-/
import NoGo4.T6
import NoGo4.T52
open NoGo4

def nums (ws : List String) : List Nat := ws.filterMap String.toNat?

def main (args : List String) : IO UInt32 := do
  let path := args.headD "testdata/vectors.txt"
  let mode := (args.drop 1).headD "PSM"
  let doP := mode.contains 'P'; let doS := mode.contains 'S'; let doM := mode.contains 'M'
  let lines ← IO.FS.lines path
  let mut nT := 0; let mut badP := 0; let mut badS := 0; let mut badW := 0
  let mut nM := 0; let mut badM := 0
  for line in lines do
    match line.splitOn " " with
    | "T" :: rest =>
      match nums rest with
      | bm :: wm :: mv :: res :: _ =>
        nT := nT + 1
        let blk := mv == 1
        if doP then
          if t6MoverLoses bm wm blk != (res == 1) then badP := badP + 1
          if t6MoverWins bm wm blk != (res == 0) then badW := badW + 1
        if doS then
          if t6MoverLosesS bm wm blk != (res == 1) then badS := badS + 1
      | _ => pure ()
    | "M" :: rest =>
      match nums rest with
      | [qb, qw, res] =>
        if doM then
          nM := nM + 1
          if t52MirrorWins qb qw != (res == 1) then badM := badM + 1
      | _ => pure ()
    | _ => pure ()
  IO.println s!"T6: {nT} cases, mismatch bit-parallel={badP} scalar={badS} wins={badW}"
  IO.println s!"T5.2: {nM} cases, mismatch={badM}"
  return (if badP + badS + badW + badM == 0 then 0 else 1)
