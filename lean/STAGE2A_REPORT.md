# Stage 2a 보고서 — 4×4 강해결: 사양, 일반 정리, 조회 구조, 게이트 실측

작성: 2026-11-26. 대상: `lean/NoGo4/`의 새 파일 다섯 개, `lean/Strong4Gate/`(생성 파일), 생성기 세 개. 도구: Lean 4.35.0, Lake 5.0.0, Mathlib 미사용.

## 0. 결론

- **사양과 일반 정리가 증명됐다** (`sorry`, `axiom` 선언, `native_decide` 0건).

  ```lean
  theorem strong_of_lists {E L : List Dir} :
    EntOK E L 0 E → LeafOK L → (lookupL E 0 (canonKey 0 0 true)).isSome = true →
    StrongValueCorrect (evalBoardWith (lookupL E))
  ```

  표의 내용은 매개변수다. Stage 2b는 샤드마다 `by decide +kernel` 정리를 만들어 `EntOK`, `LeafOK`를 채우면 된다.
- `#print axioms`: 일반 정리와 스모크 정리 모두 `[propext, Classical.choice, Quot.sound]` 이하.
- **게이트 1에서 설계를 바꿔야 하는 사실이 나왔다.** T6 단말 150개를 커널 계산 하나로 묶으면 11.6초 만에 3,027 MB를 넘어 감시 실행기가 중단시켰다. 단말마다 정리 하나로 나누면 같은 150개가 **18초, 피크 621 MB**다.
- **게이트 2**: rank 7 엔트리 250개(값 인증 + 도달 닫힘)가 **2.6초, 피크 508 MB**. 값 함수 일치 검사를 따로 돌리면 3.1초, 559 MB.
- **스모크**: 실제 rank 6 엔트리 하나를 뿌리로 한 축소 증명서에서 `Loses (toBoard 84 11) Color.black`까지 통과했다. 값 함수는 `noncomputable` 표시 없이 컴파일되고 `#eval`로 실행된다.
- **Stage 2b 추정**: 순차 빌드 약 **2.8–3.1시간**, 샤드당 피크 약 0.5–0.95 GB, 디스크 약 0.6 GB (§6).
- 70,036엔트리 전체 빌드는 하지 않았다. `certificates/` 네 파일 해시 불변, 금지어 0건.

## 1. 산출물

| 파일 | 줄 | 내용 |
|---|---:|---|
| `NoGo4/StrongSpec.lean` | 26 | `Reachable`, `StrongValueCorrect`. `NoGo4.Spec`만 import |
| `NoGo4/D8Canon.lean` | 397 | 여덟 상 `img`, 합성·역에 닫힘, `key`, `canonKey`와 D8 불변성, `small`(활성점 8개 이하)의 D8 불변성 |
| `NoGo4/StrongTable.lean` | 246 | `Tr`, `Dir`, `entryCheck`, `leafCheck`, `evalMask`, `evalBoardWith` |
| `NoGo4/StrongSound.lean` | 329 | `ValCert`, `Cert`, `leaf_value`, `table_value`, `reach_covered`, `strong_sound`, `value_iff`, `move_label` |
| `NoGo4/StrongCert.lean` | 120 | `lookupL`, `EntOK`, `LeafOK`, `strong_of_lists`, `Tr.all_node`, `agreeCheck` |
| `strong4_data.py` | 135 | 강해결 증명서를 읽기 전용으로 읽어 Lean과 같은 식으로 열쇠·자식·단말을 계산 |
| `gen_strong4_gate.py`, `gen_strong4_smoke.py` | 183, 96 | `Strong4Gate/` 생성 |
| `Strong4Gate/*.lean` | 27개 | 게이트 샤드, 스모크, 감사 (§4, §5) |

- Stage 1a의 `NoGo4/*.lean` 18개와 `Weak4/`는 고치지 않았다. `lakefile.toml`에 `Strong4Gate` 항목만 더했다.
- `strong4_data.py`가 센 수치는 `verify_output.txt`와 일치한다: 엔트리 70,036, 표로 가는 값 간선 77,955, T6로 가는 값 간선 154,960, T6 단말 정규형 73,070.

## 2. 최종 진술 계약 (`NoGo4/StrongSpec.lean`)

```lean
inductive Reachable : Board → Color → Prop where
  | init : Reachable emptyBoard Color.black
  | step {B : Board} {c : Color} {p : Pt} : Reachable B c → Legal B c p → Reachable (place B c p) c.opp

def StrongValueCorrect (val : Board → Color → Bool) : Prop :=
  ∀ B c, Reachable B c → (val B c = true → Wins B c) ∧ (val B c = false → Loses B c)
```

합법수의 표지는 `StrongSound.lean`에 따름정리로 증명했다. 두 정리 모두 공리에 기대지 않는다.

```lean
value_iff  : StrongValueCorrect val → Reachable B c → (val B c = true ↔ Wins B c)
move_label : StrongValueCorrect val → Reachable B c → Legal B c p →
             (val (place B c p) c.opp = false ↔ Loses (place B c p) c.opp)
```

Stage 2b의 최종 정리는 `StrongValueCorrect Strong4.evalBoard`이고 `Strong4.evalBoard := evalBoardWith (lookupL 표)`다.

## 3. 아키텍처

### 3.1 값 함수 (계산 가능)

```lean
def evalMask (lk : Nat → Nat → Option Nat) (b w : Nat) (blk : Bool) : Bool :=
  bif small b w then !(t6MoverLoses b w blk)
  else optNz (lk (stones b w) (canonKey b w blk))

def evalBoardWith (lk) (B : Board) (c : Color) : Bool :=
  evalMask lk (maskOf B Cell.black 16) (maskOf B Cell.white 16) (isBlack c)
```

- `small b w`는 활성점이 8개 이하라는 뜻이다. 그때는 T6, 아니면 표에서 값을 읽는다.
- `lk r k`의 `r`은 돌 수(rank), `k`는 정규형 열쇠다. 열쇠는 `b + 65536·w + 2³²·[흑 차례]`의 D8 최솟값이다. 차례를 열쇠에 넣어서 「돌 수의 홀짝이 차례를 정한다」는 논증이 필요 없다.
- 표의 값: `0`은 둘 차례인 쪽의 패배, `m + 1`은 승리(점 `m`이 이기는 수).

### 3.2 조회 구조

- **샤드 `Tr`**: 열쇠순 균형 이진 탐색 나무. 정렬이 틀려도 건전성은 깨지지 않는다 (`find`가 돌려주는 것은 나무에 실제로 있는 항목뿐이다. 빠진 항목은 부모의 검사 실패로 드러난다).
- **디렉터리 `Dir`**: 샤드를 열쇠 구간으로 가르는 이진 분기. rank마다 하나.
- **`lookupL E r k`**: 디렉터리 목록 `E`의 `r`번째에서 `k`를 찾는다. 엔트리 표 `E`(rank 0–7)와 단말 표 `L`(돌 수 0–8)을 따로 둔다.
- 샤드 하나가 `.lean` 파일 하나의 `def` 하나이므로 단일 파일이 커지지 않는다.

### 3.3 샤드가 증명하는 것

| 대상 | 정리의 꼴 | 커널이 하는 일 |
|---|---|---|
| 엔트리 샤드 `t` (rank r) | `t.all (entryCheck r (lookupL E (r+1)) (lookupL L (r+1))) = true` | 엔트리마다 아래 검사. 샤드 전체가 계산 하나 |
| T6 단말 하나 | `leafCheck k x = true` | T6 평가 한 번. **단말마다 정리 하나** |
| 단말 샤드 `t` | `t.all leafCheck = true` | 계산 없음. 위 정리들을 `Tr.all_node`로 나무 모양대로 모은다 |

`entryCheck`가 엔트리 `(b, w, 차례)`와 값 `v`에 대해 보는 것:

- `v = 0` (패배): 16개 점 가운데 합법인 것마다, 둔 뒤 국면의 값이 단말 표나 엔트리 표에 있고 「상대 승」이다.
- `v = m + 1` (승리): `m`이 합법이고 그 자식의 값이 「상대 패」다. 그리고 닫힘: 합법 자식마다 표에 있거나, 단말 표에 있거나, 활성점이 8개 이하다. rank 7이면 이 닫힘 검사를 건너뛴다 (자식은 돌이 8개라 활성점이 8개 이하임을 `small_of_stones`가 일반 정리로 보장한다).

### 3.4 T6 단말의 D8 중복 제거

값 인증에 쓰이는 T6 간선 154,960개가 정규형 73,070개로 줄어든다. 엔트리 검사는 자식의 `canonKey`로 단말 표를 조회만 하고 T6를 계산하지 않는다. T6 평가는 정규형마다 한 번이다. 단말의 값(선수 승/패)은 증명서가 정한다 (패배 엔트리의 자식은 전부 「승」, 승리 엔트리의 지정 자식은 「패」).

### 3.5 일반 정리의 줄거리 (`StrongSound.lean`)

- **`leaf_value`**: 단말 표에 있는 유효한 판은 활성점이 8개 이하이고 값이 옳다 (T6 건전성 + D8 이동).
- **`table_value`** (값 건전성): 표의 값이 옳다. `N - rank`에 대한 귀납이라 rank 7부터 0으로 내려온다.
- **`reach_covered`** (도달 완전성): `Reachable` 귀납. 도달 가능한 국면은 활성점이 8개 이하이거나 표에 있다. 부모가 표에 있으면 부모의 정규형 상에서 같은 수를 찾아 닫힘 검사를 쓰고, `canon_img`(정규형 열쇠의 D8 불변성)로 원래 자식에게 옮긴다.
- **`strong_sound`**: 위 셋과 `maskOf (toBoard b w) = b`로 `StrongValueCorrect (evalBoardWith lk)`.
- 엔트리가 유효한 판인지, |A| ≥ 9인지는 검사하지 않는다. 유효성은 도달 가능성에서 따라오고, 표에 |A| ≤ 8인 항목이 섞여 있어도 값 함수는 그 판에서 T6를 쓴다.

## 4. 게이트 실측

전부 `run_budget.py` 아래에서 돌렸다 (`ELAN_HOME=D:\TOOLS\elan`, `LEAN_NUM_THREADS=1`, 하드 상한 11,264 MB, 게이트마다 소프트 한도 3,000 MB). 자료 모듈을 먼저 빌드한 뒤 증명 모듈 하나만 따로 쟀다. 「모듈」 열은 Lake가 보고한 그 모듈의 시간, 「실행」 열은 `lake` 시작을 포함한 전체다. 동시 `lean.exe`는 모두 1이다.

| 게이트 | 내용 | 모듈 | 실행 | 트리 피크 | lean.exe 피크 | `.olean` |
|---|---|---:|---:|---:|---:|---:|
| **1. T6 단말 샤드** `LeafProof` | rank 8 단말 정규형 150개 (열쇠순 239번째 버킷, 승 131 / 패 19), 단말마다 정리 하나 | 18초 | 19.10초 | 621.3 MB | 569.6 MB | 증명 250,784 B + 자료 299,680 B |
| **2. rank 7 엔트리 샤드** `E7Proof` | rank 7 엔트리 250개 (열쇠순 88번째 버킷, 승 146 / 패 104)의 값 인증 + 도달 닫힘 | 2.6초 | 2.91초 | 508.3 MB | 455.9 MB | 증명 6,752 B + 자료 496,624 B |
| 2. 같은 버킷 `E7Agree` | 그 250개에서 `evalMask`가 표의 값과 일치 | 3.1초 | 3.33초 | 559.2 MB | 506.8 MB | 5,800 B |

- 게이트 2의 버킷은 합법 자식 2,061개, 값 간선 962개, 자식 단말 정규형 952개(자료 샤드 7개)를 가진다. 단말 표는 이 952개만 담은 디렉터리다 (전체 빌드에서는 약 240개 샤드의 디렉터리가 된다).
- `E7Agree`가 보는 것: 엔트리마다 활성점이 9개 이상이고, 돌 수가 7이고, 열쇠가 정규형이고, 표에서 자기 값으로 찾힌다. 건전성 증명에는 필요 없는 점검이다 (§3.5).

### 4.1 단말을 한 번에 묶으면 안 된다

처음에는 단말 샤드도 `gLeaf.all leafCheck = true := by decide +kernel` 하나로 만들었다. 결과 (`budget_logs/s2a_gate1_leaf150.*`):

```
exit=1  elapsed=11.59 s  peak tree WS=3027.5 MB  ABORTED: 합산 Working Set 3027.5 MB 가 한도 3000 MB 를 넘음
```

- 선언 하나를 검사하는 동안 커널 캐시가 T6의 중간값(2¹⁶비트 수)을 놓지 않아 메모리가 단말 수에 비례해 쌓인다. 원인은 추정이고, 증상은 실측이다.
- 단말마다 정리를 따로 두면 선언이 끝날 때마다 풀린다. 남는 것은 단말당 약 1.5–2 MB다.
- 엔트리 샤드는 묶어도 된다 (큰 수가 없다). 다만 한 선언 안에서 엔트리당 0.8 MB(rank 7), 2.2 MB(rank 6)씩 쌓인다.

### 4.2 보조 측정 (요청하신 세 가지 밖)

§6의 추정에 필요해서 세 개를 더 쟀다. 엔트리 전체 빌드는 아니다.

| 측정 | 내용 | 모듈 | 실행 | 트리 피크 |
|---|---|---:|---:|---:|
| `LeafBigProof` | 게이트 1과 같은 자리의 단말 300개 | 38초 | 38.67초 | 851.4 MB |
| `LeafSpreadProof` | 열쇠 공간 전체에서 478개마다 하나씩 뽑은 단말 150개 (승 123 / 패 27) | 18초 | 18.75초 | 640.9 MB |
| `E6Proof` | rank 6 엔트리 250개 (승 223 / 패 27). 자식 2,474개 중 표 2,434, 단말 26, 직접 계산 14 | 6.1초 | 6.45초 | 856.6 MB |

여기서 얻은 단가:

| 항목 | 단가 | 근거 |
|---|---|---|
| T6 단말 | 0.114–0.124초, 메모리 1.5–2.0 MB | (18 − 0.9)/150, (38 − 0.9)/300; 150 → 300에서 +230 MB, 전체 재빌드에서는 +300 MB |
| rank 7 엔트리 | 7 ms | (2.6 − 0.9)/250 |
| rank 6 엔트리 | 21 ms | (6.1 − 0.9)/250 |
| 일치 검사 | 9 ms | (3.1 − 0.9)/250 |
| 모듈 시작 | 약 0.9초 | 내용이 거의 없는 모듈의 빌드 시간 |

### 4.3 새 `NoGo4/` 파일과 전체

| 모듈 | 시간 | 비고 |
|---|---:|---|
| `StrongSpec` | 0.87초 | |
| `D8Canon` | 7.5초 | 피크 688 MB. `omega` 한 번이 2.3초, 가장 긴 커널 검사 1.13초 (여덟 값의 최솟값에 대한 증명). 폭주는 아니다 |
| `StrongTable`, `StrongSound`, `StrongCert` | 1.1초, 1.1초, 0.96초 | 150 ms를 넘는 커널 검사 없음 |

새 `NoGo4/` 모듈 다섯 개와 `Strong4Gate/` 전체를 지우고 한 번에 다시 빌드 (`s2a_full_r1`): **119.65초, 트리 피크 923.0 MB, 동시 `lean.exe` 1**.

## 5. 스모크 테스트와 공리 감사

**스모크** (`Strong4Gate/SmokeData.lean`, `SmokeProof.lean`). 실제 증명서의 rank 6 엔트리 하나(흑 `0x0054`, 백 `0x000B`, 흑 차례, 패)를 뿌리로 한 축소 증명서다: 그 엔트리, 자식인 rank 7 엔트리 6개와 rank 7 단말 2개, 그 아래 rank 8 단말 6개.

```lean
theorem smokeCert   : ValCert 8 (lookupL sE) (lookupL sL)
theorem smoke_value : Loses (toBoard 84 11) Color.black        -- table_value 로 얻는다
def     smokeEval   : Board → Color → Bool := evalBoardWith (lookupL sE)
theorem smoke_eval  : smokeEval (toBoard 84 11) Color.black = false := by decide +kernel
#eval smokeEval (toBoard 0x0054 0x000B) Color.black            -- false
```

- Stage 2b와 같은 경로를 탄다: 단말별 정리 → `Tr.all_node` → `LeafOK`, 엔트리 샤드 정리 → `EntOK` → `ValCert` → 사양의 `Loses`.
- `smoke_eval`은 커널이 사양의 판(`Pt → Cell`) 위에서 값 함수를 끝까지 계산한 것이다.
- 모듈 1.8초, 피크 361 MB. `noncomputable`은 `NoGo4/`, `Strong4Gate/` 어디에도 없다.
- 빈 판에서 시작하는 `Cert`(= `StrongValueCorrect`)는 표 전체가 있어야 하므로 스모크로는 만들 수 없다. 스모크가 확인하는 것은 값 건전성 쪽(`ValCert`, `table_value`)이다. 도달 완전성 쪽(`reach_covered`)은 일반 정리로만 증명돼 있다.

**`#print axioms`** (`budget_logs/s2a_audit.stdout.txt`):

| 대상 | 공리 |
|---|---|
| `strong_sound`, `strong_of_lists`, `table_value`, `reach_covered`, `leaf_value`, `small_img`, `Strong4Gate.smoke_value` | `[propext, Classical.choice, Quot.sound]` |
| `canon_img`, `Strong4Gate.smokeCert` | `[propext, Quot.sound]` |
| `Strong4Gate.gLeaf_ok`, `gE7_ok`, `gE7_agree`, `gE6_ok`, `smoke_eval`, `evalBoardWith`, `smokeEval` | `[propext]` |
| `value_iff`, `move_label` | 공리 없음 |

`Audit.lean`의 `example`이 `strong_of_lists`의 결론이 `NoGo4.StrongValueCorrect (NoGo4.evalBoardWith (NoGo4.lookupL E))` 그대로임을 다시 확인한다.

## 6. Stage 2b 전체 예산 추정

### 6.1 권장 샤드 크기

| 샤드 종류 | 권장 크기 | 예상 피크 | 예상 시간 | 근거 |
|---|---:|---:|---:|---|
| T6 단말 (정리는 단말마다) | **300** | 0.85–0.95 GB | 약 37초 | 실측 300개: 851 MB, 38초 |
| 엔트리 rank 7 | **250** | 약 0.5 GB | 약 2.6초 | 실측 |
| 엔트리 rank 0–6 | **250** | 약 0.86 GB | 약 6초 | rank 6 실측. rank 5 이하는 재지 않았다 |

- 모두 목표 1.5 GB 아래다. 단말 샤드를 500으로 키우면 약 1.2–1.4 GB로 목표에 바짝 붙으므로 300을 권한다.
- 한 번에 `lean.exe` 하나만 돌므로 전체 피크는 가장 큰 샤드의 피크와 같다.

### 6.2 샤드 수

| 종류 | 항목 수 | 샤드 수 |
|---|---:|---:|
| 단말 증명 (돌 8 / 7 / 6개) | 71,786 / 1,283 / 1 | 240 + 5 + 1 = **246** |
| 엔트리 증명 (rank 7 / 6 / 5 / 4 / 3 / 2 / 1 / 0) | 43,892 / 19,114 / 5,378 / 1,397 / 218 / 33 / 3 / 1 | 176 + 77 + 22 + 6 + 1 + 1 + 1 + 1 = **285** |
| 자료 모듈 (샤드 `def` 8개씩 한 파일) | 143,106 | 약 **67** |
| 디렉터리, 표, 조립, 최종 정리, 감사 | | 약 15 |
| 계 | | 약 **613 모듈** |

자료 모듈을 샤드와 1:1로 두면 531개가 되고 모듈 시작 비용만 약 8분이 든다. 그래서 `def` 여러 개를 한 파일에 묶기를 권한다 (이 크기의 자료 파일은 2a에서 재지 않았다. 250개짜리 `def` 하나는 약 0.1초였다).

### 6.3 예상 순차 빌드 시간

| 구간 | 계산 | 시간 |
|---|---|---:|
| T6 단말 | 73,070 × 0.12초 + 246 × 0.9초 | 약 8,990초 (2시간 30분) |
| 엔트리 rank 7 | 43,892 × 7 ms | 약 310초 |
| 엔트리 rank 0–6 | 26,144 × 21 ms | 약 550초 |
| 엔트리 모듈 시작 | 285 × 0.9초 | 약 260초 |
| 자료 모듈과 나머지 | | 약 150초 |
| **계** | | **약 10,300초 ≈ 2시간 50분** |
| (선택) 모든 엔트리에 일치 검사 | 70,036 × 약 8 ms | + 약 9분 |

- 중복 제거가 없으면 단말만 154,960 × 0.12초 ≈ 5.2시간이다. 정규형 73,070개로 2.4시간이 된다.
- 불확실한 점: T6 단가는 rank 8 단말 450개(서로 다른 것)에서 얻었고 표본 사이 차이는 0.114–0.124초였다. 엔트리 증명 샤드가 전체 표(자료 `.olean` 약 290 MB)를 import할 때의 시작 시간은 재지 못했다. 이 둘을 감안해 **2.8–3.1시간**으로 본다.

### 6.4 디스크

| 항목 | 단가 (실측) | 합계 |
|---|---|---:|
| 단말 하나: 자료 `.olean` 2.0 KB + 자료 `.c` 0.9 KB + 증명 `.olean` 1.67 KB + `.ilean` 0.47 KB | 5.0 KB × 73,070 | 약 368 MB |
| 엔트리 하나: 자료 `.olean` 2.0 KB + 자료 `.c` 0.56 KB + `.ilean` 0.07 KB | 2.6 KB × 70,036 | 약 183 MB |
| `.lean` 원본: 단말 136 B, 엔트리 30 B | | 약 12 MB |
| 모듈마다 붙는 작은 파일 (`.hash`, `.trace`, `setup.json`) | 약 6 KB × 613 | 약 4 MB |
| **계** | | **약 0.57 GB** |

### 6.5 중단과 재개

- 샤드 하나가 Lake 모듈 하나다. 끝난 모듈은 `.olean`과 `.trace`가 남고, 같은 명령을 다시 돌리면 Lake가 건너뛴다 (이번 작업에서도 `Replayed`로 확인).
- 중단된 모듈은 산출물이 없으므로 그 샤드만 처음부터 다시 한다. 잃는 시간은 최대 샤드 하나(약 37초)다.
- 권장 순서: ① 자료 모듈 전부 ② rank 7 엔트리 샤드 하나와 단말 샤드 하나로 게이트 (전체 표를 import했을 때의 시작 시간 확인) ③ 엔트리 샤드 전부 (약 20분) ④ 단말 샤드 전부 (약 2.5시간) ⑤ 조립과 최종 정리. 엔트리 샤드는 단말 자료만 import하고 단말 증명을 기다리지 않는다.

## 7. 지시와 다르게 했거나 직접 정한 점

1. **단말 샤드는 커널 계산 하나가 아니라 단말마다 정리 하나다** (§4.1). 샤드라는 파일 단위는 그대로다.
2. **승리 엔트리는 지정된 한 수만 값을 인증한다** (증명서의 `W <수>`와 같다). 나머지 합법수는 닫힘만 본다. 모든 자식의 값을 요구하면 필요한 단말이 73,070개보다 훨씬 많아진다.
3. **`|A| ≤ 8`의 값은 `!(t6MoverLoses …)`로 적었다.** 유효한 판에서 활성점이 8개 이하면 `t6MoverLoses`와 `t6MoverWins` 중 정확히 하나가 참임(`t6_total`)을 증명해 썼다.
4. **「버킷의 `evalBoard` 일치」는 건전성 증명에 쓰이지 않는다.** 그래서 별도 검사(`agreeCheck`)로 만들어 따로 쟀다. 2b에 넣을지는 결정해 주시면 된다 (약 9분 추가).
5. **파일**: 지시하신 `StrongSpec.lean`, `StrongSound.lean` 외에 `D8Canon.lean`, `StrongTable.lean`, `StrongCert.lean`을 새로 뒀다.
6. **보조 측정 세 개**를 요청 범위 밖에서 돌렸다 (§4.2, 합계 약 64초).

## 8. 하지 않은 것, 확인하지 못한 것

- 70,036엔트리 전체 생성기와 `Strong4/` 본 모듈은 만들지 않았다. 지금 있는 생성기는 게이트와 스모크용이다.
- `StrongValueCorrect`를 구체적인 표에 대해 얻은 적은 없다 (스모크는 `ValCert`까지). 빈 판이 표에 있다는 조건과 `EntOK` 전체는 2b에서 처음 채워진다.
- rank 5 이하 엔트리, 돌 6–7개 단말의 단가는 재지 않았다.
- 디렉터리 깊이: 게이트의 단말 디렉터리는 샤드 7개(깊이 3)였다. 전체는 약 240개(깊이 8)라 조회가 조금 더 든다.

## 9. 무결성

- `certificates/` 네 파일의 SHA-256이 고정값과 일치한다 (2026-11-26 22:58 확인).
- **금지어 스캔**: `NoGo4/*.lean` 23개, `Weak4/*.lean` 21개, `Strong4Gate/*.lean` 27개, 루트 파일 3개, 합계 74개. `native_decide`, `sorry`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `skipKernelTC`, `admit`, `noncomputable`이 주석을 포함해 0건.
- Stage 1a의 `NoGo4/*.lean` 18개는 마지막 수정이 18:23, `Weak4/`는 19:31 (Stage 1b)이고, 이번 단계의 첫 파일은 22:33이다. `lake build NoGo4 Weak4`는 다시 빌드할 것이 없다고 답한다.
- `paper/`, 채택 장부 파일, `NoGoBench/`는 바뀌지 않았다. 증명서는 `strong4_data.py`가 읽기만 했고 `__pycache__`는 생기지 않았다.

## 10. 재현

```
cd lean
python strong4_data.py                                  # 증명서 통계 (70,036 / 77,955 / 154,960 / 73,070)
python gen_strong4_gate.py                              # Strong4Gate/ 다시 만들기
python run_budget.py --tag data  --soft-mb 3000 -- lake build Strong4Gate.LeafData Strong4Gate.E7Table Strong4Gate.E6Table
python run_budget.py --tag gate1 --soft-mb 3000 -- lake build Strong4Gate.LeafProof
python run_budget.py --tag gate2 --soft-mb 3000 -- lake build Strong4Gate.E7Proof
python run_budget.py --tag agree --soft-mb 3000 -- lake build Strong4Gate.E7Agree
python run_budget.py --tag audit --soft-mb 3000 -- lake build Strong4Gate     # 스모크 + #print axioms
```
