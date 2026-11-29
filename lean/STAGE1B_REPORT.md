# Stage 1b 보고서 — 4×4 약해결 935노드의 순수 커널 형식 증명 (완주)

작성: 2026-11-26. 대상: `lean/Weak4/` (생성 파일), `lean/gen_weak4.py`. 도구: Lean 4.35.0, Lake 5.0.0, Mathlib 미사용.

## 0. 결론

- 최종 정리가 커널 검증까지 통과했다.

  ```lean
  theorem nogo4x4_weak_solution : NoGo4.WeakSolution4x4
  ```

- `#print axioms nogo4x4_weak_solution`: `[propext, Classical.choice, Quot.sound]`. 그 밖의 공리는 없다.
- 증명서의 935노드가 전부 정리로 옮겨졌고 (노드마다 `Weak4.win_Nxxxx`), 935개 모두 루트에서 도달된다.
- 처음부터 다시 빌드(`NoGo4` + `Weak4`): **139.1초 / 139.5초, 트리 피크 450.3 / 444.8 MB, 동시 `lean.exe` 최대 1**.
- 샤드별 피크는 287–443 MB다 (목표 0.5 GB, 상한 1 GB 아래).
- `NoGo4/` + `Weak4/` 금지어 0건. `certificates/` 네 파일 해시 불변.
- Stage 1a에서 감수받은 `NoGo4/` 파일은 하나도 고치지 않았다. `lakefile.toml`에 `Weak4` 라이브러리 항목만 더했다.

## 1. 산출물

| 파일 | 내용 |
|---|---|
| `gen_weak4.py` (144줄) | 생성기. 증명서를 `gen_bench.cert_items()`로 읽기만 한다 (바이트코드 기록 없음) |
| `Weak4/R7_01.lean` … `R7_13.lean` | rank 7 T6 단말 720개, 샤드당 55–56개 |
| `Weak4/R5T.lean` | rank 5 T5.2 단말 12개 |
| `Weak4/R5_01.lean` … `R5_04.lean` | rank 5 전개 노드 170개, 샤드당 42–43개 |
| `Weak4/R3.lean` | rank 3 전개 노드 30개 |
| `Weak4/Main.lean` | rank 1 전개 노드 3개와 루트 정리 `nogo4x4_weak_solution` |
| `Weak4/Audit.lean` | `#check`, `#print axioms`, 타입 재확인용 `example` |
| `Weak4.lean` | 라이브러리 루트 (`import Weak4.Audit`) |
| `weak4_shards.txt` | 샤드 이름과 노드 수 (빌드 순서) |
| `budget_logs/w4_*`, `budget_logs/stage1b_full_r*` | 감시 실행기 로그 |

생성 파일은 21개, 6,521줄, 357 KB다. 생성기를 다시 돌리면 같은 파일이 나온다 (노드는 이름순으로 샤드에 나눈다).

## 2. 증명의 구조

노드 하나가 정리 하나다: `win_Nxxxx : WhiteWins 흑마스크 백마스크` (백 차례의 판에서 백이 이긴다). 쓰는 보조정리는 전부 Stage 1a의 `NoGo4/Cert.lean`, `NoGo4/StepSound.lean`에 있다.

| 노드 종류 | 개수 | 보조정리 | `by decide +kernel`로 닫는 조건 |
|---|---:|---|---|
| T6 단말 (rank 7) | 720 | `node_of_t6` | `okBoard`, 백의 수 `legalAt`, `t6MoverLoses` |
| T5.2 단말 (rank 5) | 12 | `node_of_t52` | `okBoard`, `legalAt`, `t52MirrorWins` |
| 전개 노드 (rank 5 / 3 / 1) | 170 / 30 / 3 | `node_of_edges'` + `forall16` | `okBoard`, `legalAt`, 그리고 흑의 응수 16개마다 아래 셋 중 하나 |
| 루트 | 1 | `root_of_edges` + `forall16` | 첫수 16개마다 `d8Match` |

전개 노드와 루트에서 흑의 응수 한 점은 다음 셋 중 하나로 처리한다.

| 응수 | 개수 | 보조정리 | 커널이 계산하는 것 |
|---|---:|---|---|
| 하위 노드로 간다 | 1,999 (루트의 16개 포함) | `edge_of_node` | 응수 뒤의 판과 하위 노드의 판이 `d8Match` |
| T6로 닫힌다 | 32 | `edge_of_t6` | `t6MoverWins` |
| 합법이 아니다 | 1,233 | `edge_illegal` | `legalAt … = false` |

- 16개 점을 빠짐없이 다루는 것은 `forall16`의 타입이 강제한다. 증명서가 흑의 합법 응수를 하나라도 빠뜨렸다면 그 점의 `edge_illegal`이 커널에서 실패한다.
- `by decide +kernel`은 모두 5,866개다. 점 번호가 16 미만이라는 조건 967개는 `by decide`다.
- 생성기와 증명서는 신뢰 대상이 아니다. 최종 정리가 기대는 것은 Lean 커널, `NoGo4/Spec.lean`의 정의(판, 군, 활로, `Valid`, `Legal`, `Wins`, `Loses`, `emptyBoard`), 표준 공리 세 개다.

## 3. 최종 감사 출력

`budget_logs/stage1b_full_r2.stdout.txt`에서 그대로 옮겼다.

```
info: Weak4/Audit.lean:6:0: nogo4x4_weak_solution : NoGo4.WeakSolution4x4
info: Weak4/Audit.lean:7:0: 'nogo4x4_weak_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Weak4/Audit.lean:12:0: def NoGo4.WeakSolution4x4 : Prop :=
NoGo4.BlackLoses NoGo4.emptyBoard
info: Weak4/Audit.lean:13:0: def NoGo4.BlackLoses : NoGo4.Board → Prop :=
fun B => NoGo4.Loses B NoGo4.Color.black
```

- `Audit.lean`의 `example : NoGo4.WeakSolution4x4 := nogo4x4_weak_solution`도 통과했다.
- 정리는 최상위 이름공간에 있다 (`nogo4x4_weak_solution`). 노드 정리는 `Weak4` 이름공간이다.
- **금지어 스캔**: `NoGo4/*.lean`, `Weak4/*.lean`, `NoGo4.lean`, `Weak4.lean` 41개 파일에서 `native_decide`, `sorry`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `skipKernelTC`, `admit`를 단어 단위로 찾았다. 주석을 포함한 원문 검색 0건, 주석을 뺀 코드 검색 0건.
- **노드 수**: `theorem win_N…` 935개, 이름 중복 없음. 증명서의 간선을 루트에서 따라가면 935개 전부에 닿는다 (Python으로 확인; Lean이 검사하는 항목은 아니다).

## 4. 빌드 예산

전부 `run_budget.py` 아래에서 돌렸다 (`ELAN_HOME=D:\TOOLS\elan`, `LEAN_NUM_THREADS=1`, 하드 상한 11,264 MB).

### 4.1 선행 확인 게이트

첫 rank 7 샤드 `Weak4.R7_01`(56노드)만 먼저 3,000 MB 한도로 빌드했다: **7.55초, 트리 피크 425.1 MB, `lean.exe` 381.9 MB, 동시 `lean.exe` 1**. 노드당 약 0.12초로 Stage 1a 실측과 같다. 이 결과를 보고 나머지를 진행했다.

### 4.2 샤드별 (하나씩 따로 빌드, 한도 3,000 MB)

시간은 `lake` 시작을 포함한 실행 전체다. 마지막 열은 §4.3의 전체 빌드 두 번에서 Lake가 보고한 모듈 시간이다.

| 샤드 | 노드 | 시간(초) | 트리 피크(MB) | lean.exe 피크(MB) | 동시 lean.exe | 전체 빌드에서(초) |
|---|---:|---:|---:|---:|---:|---:|
| `Weak4.R7_01` | 56 | 7.55 | 425.1 | 381.9 | 1 | 7.3 / 7.3 |
| `Weak4.R7_02` | 56 | 7.42 | 435.6 | 385.0 | 1 | 7.2 / 7.4 |
| `Weak4.R7_03` | 56 | 7.63 | 440.1 | 391.7 | 1 | 7.2 / 7.2 |
| `Weak4.R7_04` | 56 | 7.57 | 430.8 | 379.3 | 1 | 7.3 / 7.4 |
| `Weak4.R7_05` | 56 | 7.80 | 427.5 | 387.9 | 1 | 7.3 / 7.4 |
| `Weak4.R7_06` | 55 | 7.43 | 433.5 | 387.9 | 1 | 7.2 / 7.3 |
| `Weak4.R7_07` | 55 | 7.76 | 443.3 | 397.8 | 1 | 7.3 / 7.4 |
| `Weak4.R7_08` | 55 | 7.43 | 423.4 | 373.1 | 1 | 7.4 / 7.5 |
| `Weak4.R7_09` | 55 | 7.55 | 429.9 | 384.0 | 1 | 7.2 / 7.5 |
| `Weak4.R7_10` | 55 | 8.09 | 425.8 | 374.5 | 1 | 7.3 / 7.2 |
| `Weak4.R7_11` | 55 | 8.72 | 435.1 | 389.5 | 1 | 7.3 / 7.3 |
| `Weak4.R7_12` | 55 | 8.11 | 427.1 | 383.2 | 1 | 7.2 / 7.2 |
| `Weak4.R7_13` | 55 | 8.38 | 414.0 | 376.0 | 1 | 7.3 / 7.2 |
| `Weak4.R5T` | 12 | 6.53 | 422.6 | 370.5 | 1 | 5.9 / 5.8 |
| `Weak4.R5_01` | 43 | 3.14 | 382.2 | 354.2 | 1 | 2.7 / 2.7 |
| `Weak4.R5_02` | 43 | 3.63 | 401.0 | 362.1 | 1 | 3.2 / 3.2 |
| `Weak4.R5_03` | 42 | 2.50 | 374.7 | 349.9 | 1 | 2.2 / 2.2 |
| `Weak4.R5_04` | 42 | 2.72 | 378.1 | 337.5 | 1 | 2.4 / 2.4 |
| `Weak4.R3` | 30 | 1.80 | 357.6 | 305.4 | 1 | 1.5 / 1.4 |
| `Weak4.Main` | 3 | 1.36 | 286.8 | 234.2 | 1 | 0.9 / 0.9 |
| `Weak4.Audit` | 0 | 1.09 | 287.5 | 235.0 | 1 | 0.9 / 0.8 |
| **합계 / 최대** | **935** | **124.21** | **443.3** | **397.8** | **1** | |

### 4.3 전체 (처음부터)

`.lake/build`에서 `NoGo4*`, `Weak4*` 산출물을 지운 뒤 한 번에 빌드했다 (44개 작업).

| 실행 | 명령 | 시간 | 트리 피크 | lean.exe 피크 | 동시 lean.exe |
|---|---|---:|---:|---:|---:|
| `stage1b_full_r1` | `lake build NoGo4 Weak4` | 139.11초 | 450.3 MB | 404.1 MB | 1 |
| `stage1b_full_r2` | 같음 | 139.52초 | 444.8 MB | 393.7 MB | 1 |

- 이 가운데 `Weak4` 모듈이 약 115초, `NoGo4`가 약 24초다.
- 메모리는 샤드 수와 무관하게 0.45 GB 아래에 머문다. 한 번에 `lean.exe` 하나만 돌고, 샤드가 끝나면 프로세스가 끝나기 때문이다.

## 5. 지시와 맞춰 본 점

- **샤드 크기**: rank 7은 13개 샤드, 샤드당 55–56노드 (지시: 50–60노드, 12–15개). 피크 414–443 MB (지시: 1 GB 미만, 목표 약 0.5 GB).
- **rank 5 이하의 분할**은 지시에 없어서 직접 정했다: T5.2 단말 12개는 한 샤드(6.5초), 전개 노드 170개는 네 샤드, rank 3은 한 샤드, rank 1과 루트는 `Main`.
- **import**: 각 샤드는 `NoGo4.Cert`와, 자기 노드의 응수가 가는 하위 샤드만 import한다. 간선은 항상 rank r에서 rank r+2로 간다 (생성기가 확인).
- 지시와 다르게 한 점은 없다.

## 6. 무결성

- `certificates/` 네 파일의 SHA-256이 고정값과 일치한다 (2026-11-26 19:29 확인).
- Stage 1a 보고서 이후 새로 생기거나 바뀐 파일은 `lean/gen_weak4.py`, `lean/Weak4/*`, `lean/Weak4.lean`, `lean/weak4_shards.txt`, `lean/lakefile.toml`, 이 보고서, `lean/budget_logs/`, `lean/.lake/`뿐이다. `paper/`, 채택 장부 파일, `NoGoBench/`, `NoGo4/`는 바뀌지 않았다.
- `verify_weak4.py`는 `gen_bench.py`를 거쳐 읽기 전용으로 import했고 `__pycache__`는 생기지 않았다.

## 7. 재현

```
cd lean
python gen_weak4.py                                                   # Weak4/ 다시 만들기
python run_budget.py --tag gate -- lake build Weak4.R7_01             # 게이트
python run_budget.py --tag full -- lake build NoGo4 Weak4             # 전체. 감사 출력은 budget_logs/full.stdout.txt
```

## 8. 범위 밖

- 강해결 증명서(70,036엔트리, Stage 2)는 손대지 않았다.
- 논문(`paper/`) §7.5 반영은 하지 않았다.
