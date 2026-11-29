/-
Test/CrossCheck.lean -- 파이썬 검증기(verify_weak4.py) 의 값과 Lean 프로토타입의 값을 대조한다.
커널 평가가 아니라 컴파일된(해석기) 실행이다.  벤치마크 전에 구현이 같은 함수를 계산하는지 확인하는 용도.

  lake env lean --run Test/CrossCheck.lean testdata/vectors.txt
-/
import NoGoBench
open NoGo

/-- 2^16 비트 Nat 의 원소 수 (SWAR). -/
def popBig (x : Nat) : Nat :=
  let m1 := U16 / 3
  let m2 := U16 / 5
  let m4 := U16 / 17
  let m8 := U16 / 257
  let m16 := U16 / 65537
  let m32 := U16 / 4294967297
  let a := x - ((x >>> 1) &&& m1)
  let b := (a &&& m2) + ((a >>> 2) &&& m2)
  let c := (b + (b >>> 4)) &&& m4
  let d := (c + (c >>> 8)) &&& m8
  let e := (d + (d >>> 16)) &&& m16
  let f := (e + (e >>> 32)) &&& m32
  f % 18446744073709551615

/-- loseAt 와 같은 계산을 하면서 깊이별 (|V|, |L|) 을 모은다.  결과 리스트는 깊이 d, d+1, ..., n 순. -/
def levelCounts (VALID n : Nat) : Nat → Bool → Nat → Nat × List (Nat × Nat)
  | 0, _, R => let V := VALID &&& R; (V, [(popBig V, popBig V)])
  | f+1, blk, R =>
    let off := bif blk then 0 else 8
    let (L', cs) := levelCounts VALID n f (not blk) (reachNext R off n)
    let V := VALID &&& R
    let L := V &&& (U16 ^^^ shadow L' off n)
    (L, (popBig V, popBig L) :: cs)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def normSet (l : List Nat) : List Nat := l.foldl (fun acc x => insertSorted x acc) []

def nums (ws : List String) : List Nat := ws.filterMap String.toNat?

def pairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

def edgesOf : List Nat → List Edge
  | q :: tb :: tw :: rest => Edge.mk q tb tw :: edgesOf rest
  | _ => []

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- 한 줄을 검사한다.  (종류, 통과 여부). -/
def checkLine (line : String) : Option (Char × Bool) :=
  match line.splitOn " " with
  | [] => none
  | kind :: rest =>
    let v := nums rest
    match kind, v with
    | "B", [b, w, vld, lb, lw, ck, n] =>
      some ('B', b2n (valid b w) == vld && legalMask b w true 16 == lb && legalMask b w false 16 == lw
                 && canonKey b w == ck && (signature b w).n == n)
    | "X", [b, w, vld, ck] => some ('X', b2n (valid b w) == vld && canonKey b w == ck)
    | "S", b :: w :: n :: sB :: sW :: tB :: tW :: nb :: more =>
      let sg := signature b w
      let rB := more.take nb
      let rW := (more.drop nb).drop 1
      some ('S', sg.n == n && sg.sB == sB && sg.sW == sW && sg.tB == tB && sg.tW == tW
                 && normSet sg.rB == normSet rB && normSet sg.rW == normSet rW)
    | "T", b :: w :: blk :: res :: n :: lv =>
      let sg := signature b w
      let black := blk == 1
      let (_, cs) := levelCounts (validSet sg) sg.n sg.n black 1
      some ('T', sg.n == n && b2n (t6MoverLoses b w black) == res && b2n (t6MoverWins b w black) == 1 - res
                 && b2n (t6MoverLosesS b w black) == res && cs.reverse == pairs lv)
    | "M", [b, w, res] => some ('M', b2n (t52MirrorWins b w) == res)
    | "N", bm :: wm :: r :: v' :: t6m :: ne :: more =>
      let es := edgesOf (more.take (3 * ne))
      let expect := (more.drop (3 * ne)).headD 2
      some ('N', b2n (nodeCheck bm wm r v' t6m es) == expect)
    | _, _ => none

def kindIdx (k : Char) : Nat := (['B', 'X', 'S', 'T', 'M', 'N'].idxOf k)

def main (args : List String) : IO UInt32 := do
  let path := args.headD "testdata/vectors.txt"
  let lines ← IO.FS.lines path
  let mut ok : Array Nat := Array.replicate 7 0
  let mut bad : Array Nat := Array.replicate 7 0
  let mut unread := 0
  let mut shown := 0
  for line in lines do
    match checkLine line with
    | none => unread := unread + 1
    | some (k, true) => ok := ok.modify (kindIdx k) (· + 1)
    | some (k, false) =>
      bad := bad.modify (kindIdx k) (· + 1)
      if shown < 10 then
        IO.println s!"MISMATCH: {line.take 200}"
        shown := shown + 1
  let mut total := 0
  for k in ['B', 'X', 'S', 'T', 'M', 'N'] do
    IO.println s!"{k}: ok {ok[kindIdx k]!}  mismatch {bad[kindIdx k]!}"
    total := total + bad[kindIdx k]!
  IO.println s!"unreadable lines: {unread}"
  IO.println (if total == 0 && unread == 0 then "RESULT: PASS" else "RESULT: FAIL")
  return (if total == 0 && unread == 0 then 0 else 1)
