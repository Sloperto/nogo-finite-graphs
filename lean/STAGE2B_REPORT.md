# Stage 2b 보고서 — 4×4 강해결 70,036엔트리 + 73,070 T6 단말의 순수 커널 형식 증명 (완주)

작성: 2026-11-27. 대상: `lean/Strong4/`, `lean/gen_strong4.py`, `lean/build_strong4.sh`. 도구: Lean 4.35.0, Lake 5.0.0, Mathlib 미사용.

## 0. 결론

- 최종 정리 세 개가 커널 검증을 통과했다.

  ```lean
  theorem nogo4x4_strong_solution : NoGo4.StrongValueCorrect Strong4.evalBoard
  theorem nogo4x4_strong_move_label {B : NoGo4.Board} {c : NoGo4.Color} {p : NoGo4.Pt}
      (hR : NoGo4.Reachable B c) (hL : NoGo4.Legal B c p) :
      Strong4.evalBoard (NoGo4.place B c p) c.opp = false ↔ NoGo4.Loses (NoGo4.place B c p) c.opp
  theorem nogo4x4_empty_eval : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false
  ```

- **공리**: 앞의 둘은 `[propext, Classical.choice, Quot.sound]`, `nogo4x4_empty_eval`은 `[propext]`.
- **값 함수**: `Strong4.evalBoard := NoGo4.evalBoardWith (NoGo4.lookupL Strong4.E)`는 계산 가능하다.
- **금지어**: `NoGo4/` + `Weak4/` + `Strong4/` 673개 파일과 루트 3개에서 0건 (주석 포함).
- **예산**: 모든 단계의 실행 시간 합계 9,320.5초(2시간 35분), 최대 트리 피크 1,126.8 MB, 동시 `lean.exe` 최대 1.
- **게이트 ②**: 피크 516 / 759 / 879 MB로 2,500 MB 기준 아래라 멈추지 않고 진행했다.
- **디스크**: `Strong4`의 `.lean` 12.1 MB + `.olean` 353.6 MB = 365.7 MB. `.c`·`.ilean`·기타까지 넣으면 521.2 MB.
- **무결성**: `certificates/` 네 파일 해시 불변. `paper/`, 채택 장부, `NoGoBench/`, `NoGo4/`, `Weak4/`, `Strong4Gate/`는 바뀌지 않았다.
- `agreeCheck`는 넣지 않았다.

## 1. 산출물

| 파일 | 수 | 내용 |
|---|---:|---|
| `gen_strong4.py` | 259줄 | 생성기. 증명서를 `strong4_data.py`(Stage 2a)로 읽기만 한다. 결정적이다 (§8) |
| `build_strong4.sh` | 15줄 | `strong4_stages/<단계>.txt`의 모듈을 `run_budget.py` 아래에서 빌드. 실패하면 멈춘다 |
| `Strong4/Lemmas.lean` | 1 (손으로 씀) | `allP_shard`, `allP_split`, `entOK_cons'` |
| `Strong4/D/*.lean` | 72 | 자료 묶음 (엔트리 40, 단말 32). 샤드 `def` 8개씩 |
| `Strong4/Dir/*.lean` | 11 | 디렉터리 `ED0`..`ED7`, `LD6`, `LD7`, `LD8` |
| `Strong4/P/E*.lean` | 285 | 엔트리 샤드 검사. 샤드마다 `by decide +kernel` 하나 |
| `Strong4/P/L*.lean` | 246 | T6 단말 샤드. 단말마다 정리 하나 + `Tr.all_node` 조립 |
| `Strong4/A/*.lean` | 11 | rank별로 디렉터리 모양대로 모은 정리 `AE0`..`AE7`, `AL6`..`AL8` |
| `Strong4/Table.lean`, `Main.lean`, `Audit.lean`, `Strong4.lean` | 4 | 표 `E`, `L`, 값 함수, 최종 정리, 감사, 루트 |
| `strong4_shards.txt`, `strong4_stages/*.txt` | | 샤드 목록, 단계별 빌드 대상 |

샤드 수는 다음과 같다.

| 구분 | 샤드 수 |
|---|---|
| 엔트리 (rank 0–7) | 1, 1, 1, 1, 6, 22, 77, 176 (샤드당 최대 250개) |
| 단말 (돌 6 / 7 / 8개) | 1, 5, 240 (샤드당 최대 300개) |

`lakefile.toml`에는 `Strong4` 항목만 더했다.

## 2. 최종 감사 출력

`budget_logs/s2b_s5_main.stdout.txt`에서 옮겼다.

```
nogo4x4_strong_solution : NoGo4.StrongValueCorrect Strong4.evalBoard
@nogo4x4_strong_move_label : ∀ {B : NoGo4.Board} {c : NoGo4.Color} {p : NoGo4.Pt},
  NoGo4.Reachable B c →
    NoGo4.Legal B c p → (Strong4.evalBoard (NoGo4.place B c p) c.opp = false ↔ NoGo4.Loses (NoGo4.place B c p) c.opp)
nogo4x4_empty_eval : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false
Strong4.entOK : NoGo4.EntOK Strong4.E Strong4.L 0 Strong4.E
Strong4.leafOK : NoGo4.LeafOK Strong4.L
Strong4.root : (NoGo4.lookupL Strong4.E 0 (NoGo4.canonKey 0 0 true)).isSome = true
'nogo4x4_strong_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'nogo4x4_strong_move_label' depends on axioms: [propext, Classical.choice, Quot.sound]
'nogo4x4_empty_eval' depends on axioms: [propext]
'Strong4.entOK' depends on axioms: [propext, Quot.sound]
'Strong4.leafOK' depends on axioms: [propext]
'Strong4.root' depends on axioms: [propext]
'Strong4.evalBoard' depends on axioms: [propext]
def Strong4.evalBoard : NoGo4.Board → NoGo4.Color → Bool :=
NoGo4.evalBoardWith (NoGo4.lookupL Strong4.E)
'nogo4x4_weak_solution_from_strong'' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `Audit.lean`의 `example : NoGo4.StrongValueCorrect Strong4.evalBoard := nogo4x4_strong_solution`도 통과했다. `nogo4x4_empty_eval`에도 같은 꼴의 `example`이 있다.
- `#print NoGo4.StrongValueCorrect`와 `#print NoGo4.Reachable`은 Stage 2a에서 감수받은 정의 그대로다.
- `nogo4x4_weak_solution_from_strong'`는 덤이다 (§6).
- **금지어 스캔**: `NoGo4/*.lean` 23개, `Weak4/*.lean` 21개, `Strong4/**/*.lean` 629개, `NoGo4.lean`·`Weak4.lean`·`Strong4.lean` 3개. `native_decide`, `sorry`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `skipKernelTC`, `noncomputable`, `admit`을 단어 단위로 찾았고, 원문 0건, 주석을 뺀 코드 0건이다.

## 3. 증명의 조립

- **엔트리 샤드** `PE{r}_{sss}`: `E{r}_{sss}.all (entryCheck r (Dir.find X) (Dir.find Y)) = true`. 여기서 `X`, `Y`는 rank r + 1의 디렉터리 상수다 (`ED{r+1}`, `LD{r+1}`, 없으면 `Dir.empty`). 그래서 샤드 모듈은 표 전체가 아니라 다음 rank의 디렉터리만 import한다.
- **단말 샤드** `PL{n}_{sss}`: 단말마다 `leafCheck k x = true`를 따로 증명한 뒤 `Tr.all_node`로 나무 모양대로 모은다 (Stage 2a §4.1).
- **rank별 조립** `AE{r}`, `AL{n}`: 디렉터리 모양대로 `allP_split`, `allP_shard`로 모은다.
- **`Main`**:
  - `Strong4.entOK`: `entOK_cons'` 여덟 번. 각 rank에서 「점마다 `lookupL E (r+1) k = D.find k`」는 `fun _ => rfl`로 닫힌다.
  - `Strong4.leafOK`: `LeafOK.cons` 아홉 번 (돌 0–5개는 `Dir.empty_allP`).
  - `Strong4.root`: `by decide +kernel`.
  - 최종 정리는 `strong_of_lists`와 `move_label`을 적용한 것뿐이다.
- **`nogo4x4_empty_eval`**: `by decide +kernel`. 커널이 사양의 빈 판(`Pt → Cell`)에서 `maskOf`, `small`, `canonKey`, `ED0` 조회를 끝까지 계산한다.

## 4. 예산

전부 `run_budget.py` 아래에서 돌렸다 (`ELAN_HOME=D:\TOOLS\elan`, `LEAN_NUM_THREADS=1`, 하드 상한 11,264 MB, 소프트 한도 3,000 MB, 파이프 미사용, 5초 간격 기록). 로그는 `budget_logs/s2b_*`에 있다.

| 단계 | 내용 | 시간(초) | 트리 피크(MB) | 동시 lean.exe |
|---|---|---:|---:|---:|
| ① `s1_data` | 자료 묶음 72 + 디렉터리 11 | 127.81 | 392.0 | 1 |
| ② `s2_gate_E7` | 엔트리 샤드 `E7_088` (249개) | 2.98 | 515.7 | 1 |
| ② `s2_gate_E5` | 엔트리 샤드 `E5_011` (245개) | 5.34 | 759.3 | 1 |
| ② `s2_gate_L8` | 단말 샤드 `L8_120` (299개) | 35.05 | 878.8 | 1 |
| ③ `s3_entries_r7` | rank 7 샤드 176 + `A.E7` | 383.65 | 613.7 | 1 |
| ③ `s3_entries_r6` | rank 6 샤드 77 + `A.E6` | 406.11 | **1,126.8** | 1 |
| ③ `s3_entries_r5` | rank 5 샤드 22 + `A.E5` | 105.91 | 776.9 | 1 |
| ③ `s3_entries_r4` … `r0` | 샤드 6, 1, 1, 1, 1 + 조립 | 29.86 / 5.61 / 2.58 / 2.15 / 1.95 | 746.4 이하 | 1 |
| ④ `s4_leaves_01` … `05` | 단말 샤드 50, 50, 50, 50, 46 | 1,689.52 / 1,691.15 / 1,646.13 / 1,677.04 / 1,498.67 | 1,000.6–1,030.3 | 1 |
| ④ `s4_leaves_assembly` | `A.L6`, `A.L7`, `A.L8` | 3.63 | 408.3 | 1 |
| ⑤ `s5_main` | `Table`, `Main`, `Audit`, 루트 | 5.35 | 441.9 | 1 |
| **계** | 669개 모듈 | **9,320.5 (2시간 35분)** | **1,126.8** | **1** |

| 구간 | 시간 |
|---|---:|
| ①+② | 171.2초 |
| ③ 엔트리 전체 | 937.8초 (15.6분) |
| ④ 단말 전체 | 8,206.1초 (2시간 17분) |
| ⑤ | 5.4초 |

- **모듈별 시간** (Lake 보고값):
  - 엔트리 샤드 285개: 합계 922초, 최장 `E6_016` 8.2초.
  - 단말 샤드 246개: 합계 8,090초, 최장 `L8_063` 36.0초. 단말 하나에 평균 0.111초(모듈 시작 포함)다.
- **최대 피크 1,126.8 MB**는 `s3_entries_r6` 단계가 끝날 무렵(402.5초) 기록됐다. 5초 간격 표본이라 정확히 어느 모듈인지는 로그로 가릴 수 없다. 이 단계의 마지막 모듈은 rank 6 샤드 몇 개와 `A.E6`(1.0초)다. rank 6 샤드는 `ED7` 아래 자료 묶음 22개를 import하므로 그쪽일 가능성이 높다 (추정).
- **Stage 2a 추정과 비교**:
  - 시간: 추정 2.8–3.1시간, 실제 2.59시간.
  - 메모리: 단말 샤드 추정 0.85–0.95 GB, 실제 1.00–1.03 GB.
  - 엔트리 샤드: rank 6이 추정 0.86 GB보다 높게 나왔다. 전체 표를 import한 영향으로 보인다 (추정).
  - 모두 목표 1.5 GB 아래다.

## 5. 디스크 (`Strong4`)

| 항목 | 바이트 |
|---|---:|
| `.lean` 원본 (`Strong4/` 629개 + `Strong4.lean`) | 12,089,337 (12.1 MB) |
| `.lake/build/lib/lean/Strong4` `.olean` | 353,643,192 (353.6 MB) |
| `.ilean` | 39,168,178 |
| `.lake/build/ir/Strong4` `.c` | 112,612,069 |
| `.setup.json`, `.trace`, `.hash` | 3,685,789 |
| **`.lean` + `.olean`** | **365.7 MB** |
| 전부 | 521.2 MB |

Stage 2a 추정은 0.57 GB였다.

## 6. 지시와 다르게 했거나 직접 정한 점

1. **`Strong4/Lemmas.lean`은 손으로 쓴 파일이다** (29줄, 정리 세 개). 나머지 `Strong4/` 파일은 모두 생성 파일이다. 생성하지 않은 까닭: 이 세 정리는 표 내용과 무관한 일반 정리이고, Stage 1a·2a의 `NoGo4/` 파일을 고치지 말라는 조건 때문에 `NoGo4/`에 둘 수 없었다.
2. **엔트리 샤드는 다음 rank의 표를 `lookupL E (r+1)`이 아니라 디렉터리 상수로 적는다.** 샤드 모듈이 표 전체를 import하지 않게 하려는 것이다. `entOK_cons'`가 두 꼴을 잇는다 (§3). 이 방식이 통하는지는 시작 전에 Stage 2a의 스모크 자료로 먼저 확인했다.
3. **`Audit.lean`에 덤 정리 하나를 더했다**:

   ```lean
   theorem nogo4x4_weak_solution_from_strong' : NoGo4.WeakSolution4x4 :=
     (nogo4x4_strong_solution _ _ NoGo4.Reachable.init).2 nogo4x4_empty_eval
   ```

   강해결에서 약해결이 다시 나온다는 점검이다. Stage 1b의 `nogo4x4_weak_solution`과는 독립이다. 필요 없으면 생성기에서 세 줄을 지우면 된다.
4. **단계 ③–⑤는 백그라운드 실행 하나로 이어서 돌렸다** (`build_strong4.sh`가 단계마다 `run_budget.py`를 따로 부르므로 기록은 단계별로 남는다). 단계 ④는 단말 샤드 50개씩 다섯 구간이다.

## 7. 무결성

- `certificates/` 네 파일의 SHA-256이 고정값과 일치한다 (2026-11-27 09:12 확인).

  ```
  2a24bdfd…066d1  weak4_white_win/certificate.txt
  c908b09f…61aa0  weak4_white_win/verify_weak4.py
  75157c5f…44b58  strong4_full/certificate.txt
  5e7d775e…f6cf6  strong4_full/verify_strong4.c
  ```

- **Stage 2a 보고서 이후 새로 생기거나 바뀐 파일**: `lean/Strong4/`, `lean/Strong4.lean`, `lean/gen_strong4.py`, `lean/build_strong4.sh`, `lean/strong4_shards.txt`, `lean/strong4_stages/`, `lean/lakefile.toml`, 이 보고서, `lean/budget_logs/`, `lean/.lake/`뿐이다. 그 밖의 파일은 바뀌지 않았다.
  - 시험 중에 만든 `lean/Test/Strong4Try.lean`은 지웠다.
  - `paper/`, 채택 장부 파일, `NoGoBench/`, `NoGo4/`(Stage 1a·2a), `Weak4/`, `Strong4Gate/`는 그대로다.
  - `__pycache__`는 생기지 않았다.
- **증분 빌드 확인**: 끝난 뒤 `lake build NoGo4 Weak4 Strong4Gate Strong4`를 다시 돌리면 1.31초 만에 다시 빌드할 모듈 없이 끝나고, 감사 출력이 그대로 다시 나온다.

## 8. 재현과 재개

```
cd lean
python gen_strong4.py                    # Strong4/ (Lemmas.lean 제외), strong4_stages/, strong4_shards.txt
./build_strong4.sh s1_data               # ① 자료
./build_strong4.sh s2_gate_E7 s2_gate_E5 s2_gate_L8                                   # ② 게이트
./build_strong4.sh s3_entries_r7 s3_entries_r6 s3_entries_r5 s3_entries_r4 \
                   s3_entries_r3 s3_entries_r2 s3_entries_r1 s3_entries_r0           # ③ 엔트리
./build_strong4.sh s4_leaves_01 s4_leaves_02 s4_leaves_03 s4_leaves_04 s4_leaves_05 \
                   s4_leaves_assembly                                                 # ④ 단말
./build_strong4.sh s5_main               # ⑤ 최종 정리와 감사 (출력: budget_logs/s2b_s5_main.stdout.txt)
```

- **결정성**: 생성기를 작업 폴더 밖에서 다시 돌린 결과를 `Strong4/`, `Strong4.lean`, `strong4_stages/`, `strong4_shards.txt`와 비교했고 전부 같았다.
- **재개**: 중간에 끊기면 같은 명령을 다시 돌린다. Lake가 끝난 모듈을 건너뛰므로 잃는 것은 진행 중이던 모듈 하나(최대 약 36초)다.
- 한 번에 하려면 `./build_strong4.sh s1_data s3_entries_r7 … s5_main`처럼 이어 쓰면 된다. 약 2.6시간이 걸린다.
