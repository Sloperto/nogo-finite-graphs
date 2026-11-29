# 검증용 오라클 (증명 아님)

`oracle4.c` — NoGo 4×4 전수 역행 계산기. **수기 증명의 근거로 인용하지 않는다.** 용도는 후보 결론의 사전 점검, 일반 정리 추측의 반례 탐색, 장부 범위 계측뿐이다.

- 규칙: 흑 선, 포획·자살·패스 금지, 합법수 없으면 패. 좌표 `a1` = 열 a–d, 행 1–4 (D8 대칭이라 승패값은 좌표 관례와 무관).
- 빌드: `gcc -O2 -o oracle4.exe oracle4.c`
- `oracle4.exe` → 전체 회귀: `R=5820817 W=3823582 L=1997235 root=LOSE` (2026-10-12 기록과 일치, 2026-11-25 확인)
- `oracle4.exe Ba3 Wa1 Bb1 Wa2 Ba4` → 수순 합법성·차례 검사 후 국면값과 모든 합법수의 행동값 출력

## 2026-11-25 중단 시점 후보 대조 결과

모두 오라클과 **일치** (불일치 0건).

| 국면 | 기록상 주장 | 오라클 |
|---|---|---|
| S = U Ba4 (White) | LOSE | LOSE (10수 전부 LOSE) |
| U (Black) | WIN via a4 | WIN (a4 포함) |
| V (Black) | WIN via d3 | WIN (d3, b4, d4) |
| P (White) | WIN {b4,c2}, 나머지 9수 LOSE | 정확히 일치 |
| Qa4 Wc2 / Qa4 Wc3 (Black) | LOSE / LOSE(조건부) | LOSE / LOSE |
| A6 = Qa4 Wb2 | c3·d4 WIN, c1·c2·d1·d2·d3·b3·b4·c4 LOSE | 정확히 일치 → A6 Black WIN, 즉 Qa4 Wb2는 White LOSE |
| C4 = A6 Bc4 (White) | d4 WIN, 나머지 7수 LOSE → White WIN | 정확히 일치 (승인 대기 건) |
| Qa4 Wb3 (Black) | b4·c1 LOSE 후보 | 9수 전부 LOSE → Qa4 Wb3 = White WIN |
| Qa4 Wb3 Bc3 (White) | b2·c1·c2 LOSE, d1·c4 WIN | 일치 (d2·d4도 WIN, d3 LOSE) |
| Qa4 Wb4 (Black) | b3·c1·c3·c4 LOSE 후보 | 일치. 단 c2·d2·d4 WIN → Qa4 Wb4 = White LOSE |
| R = Qa4 Wb4 Bc1 Wd1 | 6수 전부 LOSE, 지정 응수 Wc2/Wd2/Wc2/Wd4/Wd4/Wc2 | 전부 일치 |

Qa4 전체 마스크(오라클): WIN {c2, c3, b3, d4} / LOSE {c1, d1, b2, d2, d3, b4, c4}.

규모 참고: rank ≥ 9 = 4,480,912 (7빈점 이하 정리로 포괄), rank ≤ 8 = 1,339,905 (미포괄 잔여 모집단).

## 진단 도구 (2026-11-25 추가)
- `oracle4.exe --dump <out> <maxrank>`: rank ≤ maxrank 도달 국면의 D8 대칭류 대표 (id, rank, 값 코드, 류 크기, 1수 결정 여부)
- `oracle4.exe --table <out>`: 3^16 바이트 값표 (0 도달 불가, 1 WIN, 2 LOSE)
- `diag_lowrank.py`: 리포트 R01의 모든 표 계측 (자산 커버리지, 정준 축약 R/R+삭제/R⁺ 동치류, β·성분·전용점 프로파일)
- `probe_mirror.py`: 180° 회전+색교환 흉내 전략 시험 (음성 결과)
- `check_rplus.py`: T2 검증 — 단조성·합법성 판정식·갱신식 정확 대조와 R⁺ 동치류 값 충돌 (전 rank)
- `lowrank_clues.py`: rank 1–4 흉내 응수 구조 (R02 §2.1–2.2)
- `probe_sufficient.py`: 개수형 단방향 충분조건 탐색 (R02 §2.3)
- `check_sig8.py`: NoGo8⁺ 서명 Σ8⁺ (blocker ≤ 4, 비교용 ≤ 3) 충분성 시험 (R02 §3.4)
- `gate8.c` (+ `mk4x4.py`, `mkgeneral.py`, `agg_gate8.py`): 임의 유한 단순 그래프용 R⁺ 배치 게임 해석기. 물리 전수 탐색·실현 가젯 대조, TL·TS 닫힌식 시험, 층별 깊은 상태 프로파일 (R03 §2)
- `mirror_symmetric.py`: 대칭 국면 전수 — 흉내 불법 = MA(흉내 단수)뿐인지, 흉내 전략 성패 (R03 §3.1)
- `mirror_depth.py`, `mirror_exc_geom.py`: 지평(H9/H9A3/H8)까지 「흉내 + 예외」 예외 수와 기하 (R03 §3.2–3.3)
- `check_mirror_lemma.py`: T5.1 전수 대조 — 180° 회전, 좌우·상하 반사(q ~ σq 포함) (R04 §1)
- `r04_pairing.py`: 1-swap 재짝짓기 흉내와 MA 차단 시험 (R04 §2)
- `r04_dominance.py`, `r04_split.py`: rank ≤ 8 동치수·지배수(SD1–3)·분리합 비율 (R04 §3)
- `gate8.c` 갱신: 실현 가젯의 Fr(P*) = {f}, A(P*) = A 직접 대조 (실패 시 real = -3)
- `r05_features.py`, `r05_trees.py`: rank 8 정적 특징 51개와 얕은 결정트리·순수 리프 커버 (R05 §1)
- `r05_kernel.py`, `r05_kernel_mirror.py`, `r05_kernel_seed.py`: 채택 정리(T1, A3, T5.2) 단말 위 백 필승 전략 DAG 크기, D8/R⁺ 합류 (R05 §2)
- `t6check.c`: T6 닫힌식 사슬(Σ8⁺만 읽는 상향식 집합 연산)과 실제값(oracle4 값표 / 물리 전수 탐색)의 전 수준 대조 — 유효성·값·모든 수 표지·조기 종료·고정점, 변이 2종 (T6 자가 검수 §B)
- `check_t7.py`: T7 대조(일반 그래프 물리 규칙) — T7.1 H ⊔ H 사본 교환(MA·흉내 불법·전략 실패·빈 판 값), T7.2 흉내 불법 대 「MA 또는 CA」(3×3 전수, 5×5 무작위, 고정점 1개 무작위 그래프), 3×3 중앙 흉내 (T7 자가 검수 §B). 로그 `data/check_t7.log`
- `r06solve.c`: 일반화 자료(S_c 자유) 위 추상 배치 게임 해석기, |A| ≤ 16 — 차단기 변형의 단조성 검사(G/E 줄), 임의 자료 값(D 줄), 순수 흉내 전략(M 줄) (R06 §1–2)
- `r06_common.py`, `r06_classes.py`, `r06_poset.py`: 키 (S_흑, S_백, T_흑, T_백, 선수)의 정준형·자기동형, 원소 (𝓕_흑, 𝓕_백), 자연 비교쌍·반사슬·승자 차단기 내림 (R06 §1)
- `r06_sym.py`: 잔여의 색교환 대합 대칭(키/완전/기하), 순수 흉내 판정, T8 경유 대칭 (R06 §2)
- `r06_templates.py`: rank 5–7 잔여의 돌·창 부분배치 템플릿, 순수성, 탐욕 커버, 값 섞은 대조군 (R06 §3)
- `r06_kernel_nodes.py`, `r06_kernel.py`: R05 커널의 rank 7 백 결정 국면 추출과 T8·템플릿 압축 (R06 §4). `r05_kernel_mirror.py`에 `collect` 인자와 main 가드 추가
- `mkgeneral.py big`: 활성점 9–12개 표본 (R06 단조성 검사용; 기본·tight 출력 불변)

## 인증 증명서와의 관계
- `certificates/weak4_white_win/gen_weak4.py`(증명서 생성기)는 `r05_kernel_mirror.py`와 값표를 쓴다. 같은 폴더의 검증기 `verify_weak4.py`는 이 폴더(`tools/`)의 어떤 코드도, 값표도 읽지 않는다.
- `certificates/strong4_full/gen_strong4.py`(강해결 증명서 생성기)와 `selftest_t6.c`(자체 점검)는 값표와 `orbits_all.bin`을 쓴다. 검증기 `verify_strong4.c`는 쓰지 않는다.
