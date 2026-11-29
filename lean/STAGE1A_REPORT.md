# Stage 1a 보고서 — 사양과 건전성 정리 (NoGo 4×4 약해결, Lean 4)

작성일 2026-11-26. 대상: `lean/NoGo4/` (Lean 4.35.0, Lake 5.0.0, Mathlib 없음).

## 0. 결론

- 다섯 층(사양, D8, T5.2, T6, 1-ply 조합)의 정리가 전부 증명됐다. `NoGo4/`에 `sorry`, `axiom` 선언, `native_decide`는 0건이다.
- 핵심 정리의 `#print axioms`는 모두 `[propext, Classical.choice, Quot.sound]`이다. Lean의 표준 공리 세 개이고, `sorryAx`와 `Lean.ofReduceBool`(= `native_decide`)는 없다. **Stage 0의 `[propext]`보다 넓다** (§3).
- 처음부터 다시 빌드: **24.2초, 트리 피크 414–426 MB** (lean.exe 단독 360–372 MB), 동시 `lean.exe` 1개.
- 스모크 테스트: 증명서의 rank 5 전개 노드 N0037이 rank 7 T6 단말 8개, T6 간선 1개, D8 대응 8개를 거쳐 `win_N0037 : WhiteWins 0x0142 0x0084`로 커널 검사됐다. T5.2 단말 N0101도 정리로 옮겼다.
- Stage 1b(935노드 샤드)는 시작하지 않았다.
- 지시와 다르게 한 점이 네 가지 있다 (§4). 모두 진술을 약하게 만들지 않는다.

## 1. 파일

| 파일 | 줄 | 내용 |
|---|---:|---|
| `NoGo4/Spec.lean` | 85 | 사양. import 없음 |
| `NoGo4/Basic.lean` | 95 | 비트마스크 `valid`, `legalAt`, `legalMask`, `okBoard`, `flipV/flipH/transp`, `d8Match` |
| `NoGo4/Bits.lean`, `Graph.lean`, `Bridge.lean` | 253 + 217 + 315 | 비트마스크 함수 = 사양 |
| `NoGo4/Symmetry.lean` | 215 | 격자 자기동형, D8 불변성 |
| `NoGo4/T52.lean`, `T52Sound.lean` | 64 + 201 | T5.2 평가기와 건전성 |
| `NoGo4/StepSound.lean` | 120 | 1-ply 조합 정리 |
| `NoGo4/T6.lean` | 207 | T6 평가기: 스칼라 판과 비트 병렬 판 |
| `NoGo4/Loops.lean` | 310 | 반복, 고정점, 번호 붙이기, 비트 산술 보조정리 |
| `NoGo4/T6Static.lean`, `T6Game.lean` | 610 + 255 | T6 1단계: 스칼라 T6의 건전성 |
| `NoGo4/T6Bits.lean` | 813 | T6 2단계: 비트 병렬 = 스칼라 |
| `NoGo4/T6Sound.lean`, `Cert.lean` | 36 + 41 | 최종 정리, 증명서 노드용 래퍼 |
| `NoGo4/Smoke.lean` | 69 | 스모크 테스트 (`gen_smoke.py`가 만든다) |
| `NoGo4/Audit.lean` | 55 | `#check`, `#print axioms` |

합계 3,961줄. Stage 0의 `NoGoBench/`, `STAGE0_BUDGET.md`, `Bench/`, `run_budget.py`, `gen_bench.py`는 손대지 않았다. `lakefile.toml`에는 `NoGo4` 라이브러리 항목만 더했다.

## 2. 핵심 정리의 타입 (`NoGo4/Audit.lean`의 `#check` 출력 그대로)

### 2.1 사양 (`Spec.lean`)

```lean
abbrev Pt := Fin 16
def Adj (p q : Pt) : Prop :=
  (p.val / 4 = q.val / 4 ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)) ∨ p.val + 4 = q.val ∨ q.val + 4 = p.val
inductive Conn (B : Board) : Pt → Pt → Prop           -- 같은 색으로 이어진 점
def HasLiberty (B : Board) (p : Pt) : Prop := ∃ q r, Conn B p q ∧ Adj q r ∧ B r = Cell.empty
def Valid (B : Board) : Prop := ∀ p, B p ≠ Cell.empty → HasLiberty B p
def Legal (B : Board) (c : Color) (p : Pt) : Prop := B p = Cell.empty ∧ Valid (place B c p)
mutual
  inductive Wins : Board → Color → Prop
    | intro {B c} (p : Pt) : Legal B c p → Loses (place B c p) c.opp → Wins B c
  inductive Loses : Board → Color → Prop
    | intro {B c} : (∀ p, Legal B c p → Wins (place B c p) c.opp) → Loses B c
end
def emptyBoard : Board := fun _ => Cell.empty
def BlackLoses (B : Board) : Prop := Loses B Color.black
def WeakSolution4x4 : Prop := BlackLoses emptyBoard      -- 최종 목표
```

### 2.2 비트마스크 = 사양

```lean
valid_iff     : ∀ {b w : Nat}, OkM b w → (valid b w = true ↔ Valid (toBoard b w))
legalAt_iff   : ∀ {b w : Nat}, OkM b w → ∀ (blk : Bool) (p : Pt),
                  legalAt b w blk ↑p = true ↔ Legal (toBoard b w) (col blk) p
legalMask_iff : ∀ {b w : Nat}, OkM b w → ∀ (blk : Bool) (p : Pt),
                  (legalMask b w blk 16).testBit ↑p = true ↔ Legal (toBoard b w) (col blk) p
```

`OkM b w`는 `b < 65536 ∧ w < 65536 ∧ b &&& w = 0`이고, `okBoard_iff : okBoard b w = true ↔ OkM b w ∧ valid b w = true`이다.

### 2.3 요청하신 다섯 정리

```lean
d8_wins_iff : ∀ {b w b' w' : Nat},
  d8Match b w b' w' = true → ∀ (c : Color), Wins (toBoard b w) c ↔ Wins (toBoard b' w') c

t52MirrorWins_sound : ∀ {b w : Nat}, t52MirrorWins b w = true → Loses (toBoard b w) Color.black

t6MoverLoses_sound : ∀ {b w : Nat} {blk : Bool},
  okBoard b w = true → t6MoverLoses b w blk = true → Loses (toBoard b w) (col blk)

t6MoverWins_sound : ∀ {b w : Nat} {blk : Bool},
  okBoard b w = true → t6MoverWins b w blk = true → Wins (toBoard b w) (col blk)

step_sound : ∀ {b w : Nat},
  OkM b w →
    ∀ (v : Pt),
      legalAt b w false ↑v = true →
        (∀ (q : Pt),
            legalAt b (w ||| bit ↑v) true ↑q = true → Wins (toBoard (b ||| bit ↑q) (w ||| bit ↑v)) Color.white) →
          Wins (toBoard b w) Color.white
```

`col true = Color.black`, `col false = Color.white`. `t52MirrorWins`는 안에서 `okBoard b w`와 `rev16 b = w`를 확인하므로 가정이 따로 없다. `t6MoverLoses_sound'` / `t6MoverWins_sound'`는 같은 정리를 `OkM b w`와 `Valid (toBoard b w)`로 적은 꼴이다.

### 2.4 T6의 두 단계

```lean
-- 1단계: 정적 유효성 정리 (Theorem 2.7)
validS_eq : ∀ {b w A cb cw : Nat},
  OkM b w → A < 65536 → Sub A (emp b w) → Sub cb A → Sub cw A → cb &&& cw = 0 → cnt A 16 ≤ 8 →
    validS b w A cb cw = valid (b ||| cb) (w ||| cw)

-- 1단계: 8활성점 규칙 (Theorem 3.14)
loseS_sound : ∀ {b w A : Nat}, ActCtx b w A →
  ∀ (f : Nat) (blk : Bool) (cb cw : Nat), PatInv A cb cw → f + cnt (cb ||| cw) 16 = cnt A 16 →
    (loseS b w A f blk cb cw = true → Loses (toBoard (b ||| cb) (w ||| cw)) (col blk)) ∧
    (valid (b ||| cb) (w ||| cw) = true → loseS b w A f blk cb cw = false →
      Wins (toBoard (b ||| cb) (w ||| cw)) (col blk))

t6MoverLosesS_sound : ∀ {b w : Nat} {blk : Bool},
  okBoard b w = true → t6MoverLosesS b w blk = true → Loses (toBoard b w) (col blk)
t6MoverWinsS_sound  : ∀ {b w : Nat} {blk : Bool},
  okBoard b w = true → t6MoverWinsS b w blk = true → Wins (toBoard b w) (col blk)

-- 2단계: 비트 병렬 = 스칼라 (가정 없음)
t6MoverLoses_eq : ∀ (b w : Nat) (blk : Bool), t6MoverLoses b w blk = t6MoverLosesS b w blk
t6MoverWins_eq  : ∀ (b w : Nat) (blk : Bool), t6MoverWins b w blk = t6MoverWinsS b w blk
```

### 2.5 Stage 1b가 쓸 래퍼

```lean
node_of_t6     : okBoard b w = true → v < 16 → legalAt b w false v = true →
                   t6MoverLoses b (w ||| bit v) true = true → WhiteWins b w
node_of_t52    : okBoard b w = true → v < 16 → legalAt b w false v = true →
                   t52MirrorWins b (w ||| bit v) = true → WhiteWins b w
node_of_edges' : okBoard b w = true → v < 16 → legalAt b w false v = true →
                   (okBoard b (w ||| bit v) = true → ∀ (q : Nat), q < 16 → EdgeOK b (w ||| bit v) q) → WhiteWins b w
edge_of_node   : d8Match (qb ||| bit q) qw tb tw = true → WhiteWins tb tw → EdgeOK qb qw q
edge_of_t6     : okBoard qb qw = true → q < 16 → t6MoverWins (qb ||| bit q) qw false = true → EdgeOK qb qw q
edge_illegal   : legalAt qb qw true q = false → EdgeOK qb qw q
root_of_edges  : (∀ (q : Nat), q < 16 → EdgeOK 0 0 q) → WeakSolution4x4
```

`WhiteWins b w := Wins (toBoard b w) Color.white`, `EdgeOK qb qw q := legalAt qb qw true q = true → WhiteWins (qb ||| bit q) qw`. `forall16`은 점 16개에 대한 증거를 하나씩 받아 `∀ q, q < 16 → P q`를 만든다.

## 3. `#print axioms`

`NoGo4/Audit.lean`이 빌드 로그(`budget_logs/stage1a_full_r2.stdout.txt`)에 찍은 결과다. 아래 20개 전부 같다.

```
'NoGo4.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

대상: `valid_iff`, `legalAt_iff`, `legalMask_iff`, `d8_wins_iff`, `t52MirrorWins_sound`, `validS_eq`, `loseS_sound`, `t6MoverLoses_eq`, `t6MoverWins_eq`, `t6MoverLoses_sound`, `t6MoverWins_sound`, `step_sound`, `node_of_edges'`, `edge_of_node`, `edge_of_t6`, `node_of_t6`, `node_of_t52`, `root_of_edges`, `Smoke.win_N0221`, `Smoke.win_N0037`.

- 세 개 모두 Lean 코어의 표준 공리다. 사용자 정의 `axiom`, `sorryAx`, `Lean.ofReduceBool`은 없다.
- Stage 0의 `decide +kernel` 정리는 `[propext]`뿐이었다. 여기서 `Classical.choice`와 `Quot.sound`가 더해진 것은 증명에 쓴 `simp`, `omega`, `simp_all`이 코어의 고전 논리 보조정리를 끌어오기 때문이다. `Classical.byContradiction`을 직접 쓴 곳은 `T6Bits.lean`의 `v1P_iff` 한 군데다.
- 이 세 공리를 `[propext]`로 줄이는 작업은 하지 않았다. 필요하면 별도 작업이다 (증명의 `simp`/`omega` 호출을 구성적 보조정리로 바꿔야 한다).
- 금지어 검사: `NoGo4/*.lean`의 코드 줄에서 `sorry`, `native_decide`, `axiom`, `admit`, `unsafe`, `implemented_by`, `extern`, `skipKernelTC` 0건 (주석 제외 `grep`).

## 4. 지시와 다르게 한 점

1. **T6 평가기를 `NoGo4/T6.lean`에 새로 정의했다.** Stage 0의 `NoGoBench.T6`를 그대로 증명하지 않았다. 달라진 점:
   - 전파 횟수를 3회에서 **7회**로 늘렸다. 그래서 2단계 등식이 「각 색 돌 4개 이하」 조건 없이 모든 서로소 패턴에서 성립한다 (`validP_slice`는 `j < 65536`만 요구). 지시하신 「`|C_B| ≤ 4 ∧ |C_W| ≤ 4`인 패턴 위에서」보다 강한 진술이다.
   - 거짓 군의 기록을 군마다가 아니라 돌마다 하나씩 두고, 크기 4 이하 필터를 없앴다. 서명 구조체 `Sig`는 만들지 않고 판 자료(`libs`, `supp`)에서 바로 읽는다.
   - 상수 `Km k`를 나눗셈 꼴 대신 배증 구성 `kmB`로 정의했다 (`testBit_kmB`가 증명된다). 비트 병렬 함수는 `U`, `km`을 매개변수로 받는다.
   - 스칼라 T6(`t6MoverLosesS`)는 압축 좌표가 아니라 **판 좌표**에서 정의했다 (패턴 = 판 마스크 `(cb, cw)`). 번호 다시 붙이기(`sel`)는 2단계에서만 나온다.
   - 비용: 커널에서 n = 8 단말 40건이 4.9초, **건당 약 0.12초** (Stage 0는 0.07초). T 벡터 1,332건 평균은 0.10초다.
2. **T5.2 평가기에 매개변수 두 개를 더했다** (`expandState fl …`, `mirrorLevels fl n …`; 실패 표지와 층 연료). 값은 Stage 0와 같고 커널 시간도 같다 (증명서 12건 6.15초, Stage 0 6.3–6.7초). 이유는 §7.
3. **D8은 `canonKey` 대신 `d8Match`로 적었다** (여덟 개 상 가운데 하나가 대상과 같다). 「또는 D8 궤도에 속하면」으로 허용하신 쪽이다.
4. **파일 이름**: T6 증명을 `T6Static`, `T6Game`, `T6Bits`, `T6Sound` 네 파일로 나눴고, T6 단말 래퍼는 `Cert.lean`에 뒀다. `StepSound.lean`에는 T6와 무관한 부분만 있다.

## 5. 검증기와의 대조

| 대조 | 방법 | 결과 |
|---|---|---|
| 비트 병렬 T6, T 벡터 1,332건 전부 (패 897, 승 435) | 커널 `by decide +kernel`, `Test/KCheckT6.lean` | 전부 통과, 137.6초, 피크 2,657 MB |
| T5.2, M 벡터 앞 60건 (참 12 = 증명서의 12건, 거짓 48) | 커널, `Test/KCheckT52.lean` | 전부 통과, 98.8초, 피크 1,230 MB |
| 스칼라 T6, T 벡터 표본 11건 | 인터프리터, `Test/CrossCheck4.lean … S` | 전부 일치, 23초 |

- 스칼라 T6는 표본 11건만 직접 대조했다. 나머지는 `t6MoverLoses_eq`(증명됨)와 비트 병렬 판의 전수 대조로 덮인다.
- T5.2는 M 벡터 317건 가운데 60건만 돌렸다 (무작위 반대칭 판은 건당 약 2초로 무겁다).
- 인터프리터(`lean --run`)에서는 비트 병렬 판이 매우 느리다 (실행 한도 500초를 넘겨 중단). 커널의 whnf 캐시가 하는 공유가 인터프리터에는 없기 때문이고, 커널 평가와는 무관하다.

## 6. 빌드 예산

전부 `run_budget.py` 아래에서 돌렸다 (`ELAN_HOME=D:\TOOLS\elan`, `LEAN_NUM_THREADS=1`, 한도 11,264 MB, 5초 간격 기록).

| 실행 | 명령 | 시간 | 트리 피크 | lean.exe 피크 | 동시 lean.exe |
|---|---|---:|---:|---:|---:|
| `stage1a_full_r1` | `lake build NoGo4` (NoGo4 산출물 삭제 뒤) | 24.20초 | 413.5 MB | 360.0 MB | 1 |
| `stage1a_full_r2` | 같음 | 24.21초 | 425.5 MB | 372.4 MB | 1 |
| `stage1a_kcheck_t6` | `lake env lean Test/KCheckT6.lean` | 137.62초 | 2,657.0 MB | 2,606.9 MB | 1 |
| `stage1a_kcheck_t52` | `lake env lean Test/KCheckT52.lean` | 98.82초 | 1,230.2 MB | 1,179.8 MB | 1 |

모듈별 시간은 0.8–2.3초다 (가장 긴 것: `Symmetry` 2.3초, `Graph` 2.2초, `Smoke` 2.2초, `T6Bits` 1.6초). 개발 중에는 3,000 MB 한도(`dev.sh`)를 걸고 빌드했다.

**Stage 1b에 영향을 주는 수치.** `decide +kernel` 정리를 한 파일에 많이 넣으면 메모리가 쌓인다: T6 단말 1,332개가 한 파일일 때 2.66 GB, 건당 약 2 MB다. 11 GB 한도 아래에서는 문제가 없지만 샤드 크기를 정할 때 고려해야 한다.

## 7. 커널 검사에서 만난 함정 (Stage 1b에도 해당)

- **닫힌 큰 수와 열린 항의 정의 동치 검사.** 커널은 양쪽에 자유변수가 없을 때만 GMP로 계산한다. `simp only [Bool.cond_true] at h`는 증명항 없이 가설을 바꾸므로 커널이 `cond true FAIL X =?= FAIL`을 떠안았고, `Nat.pow 2 65536`을 구조적으로 펼쳐 11.3 GB까지 갔다 (감시 실행기가 중단). `@[irreducible]`은 커널에 효과가 없다. 원인은 `set_option debug.skipKernelTC true in`으로 갈라 냈다 (최종 코드에는 없다).
- **대응 1**: 큰 상수와 연료를 평가기의 매개변수로 빼고 보조정리를 임의의 값에 대해 증명한다 (`fl`, `n`, `U`, `km`). 마지막 정리에서만 값을 넣는다.
- **대응 2**: rfl 꼴이 아닌 다시쓰기 규칙을 쓴다 (`cond_t`, `cond_f`, `rw_and`, `rw_or`, …; `Eq.trans rfl rfl`로 증명). `Bool.cond_false`를 쓰면 커널이 `cond false 0 (Nat.lor A B) =?= A ||| B`에서 `Nat.bitwise`를 펼쳤다 (정리 하나에 5초, 1 GB). `emp_raw`를 `rfl`로 증명했을 때는 `deep recursion detected`가 났다.
- 최종 코드에서 300 ms를 넘는 커널 검사는 없다. 17개 모듈을 `-Dprofiler=true -Dprofiler.threshold=200`으로 하나씩 돌렸을 때 200 ms를 넘은 것은 네 건이고 최대 282 ms다 (`Graph` 272, `Symmetry` 208·220, `Smoke` 282; 로그 `budget_logs/prof_*.stdout.txt`).

## 8. 재현

```
cd lean
python run_budget.py --tag stage1a_full -- lake build NoGo4      # 전체 빌드, #check / #print axioms 는 로그에
python gen_smoke.py N0037                                         # NoGo4/Smoke.lean 다시 만들기
python gen_kcheck.py 60                                           # Test/KCheckT6.lean, Test/KCheckT52.lean
python run_budget.py --tag stage1a_kcheck_t6  -- lake env lean Test/KCheckT6.lean
python run_budget.py --tag stage1a_kcheck_t52 -- lake env lean Test/KCheckT52.lean
```

## 9. 무결성

- `certificates/` 네 파일의 SHA-256이 고정값과 일치한다 (2026-11-26 18:34 다시 확인).
- `STAGE0_BUDGET.md`(13:20) 이후 수정된 파일은 `lean/NoGo4.lean`, `lean/NoGo4/*`, `lean/Test/CrossCheck4.lean`, `lean/Test/KCheck*.lean`, `lean/dev.sh`, `lean/gen_smoke.py`, `lean/gen_kcheck.py`, `lean/lakefile.toml`, 그리고 이 보고서와 `budget_logs/`뿐이다. `paper/`, 채택 장부 파일, `NoGoBench/`는 바뀌지 않았다.
