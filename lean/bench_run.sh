#!/usr/bin/env bash
# bench_run.sh TAG MODULE [run_budget 옵션...]  -- 모듈의 이전 산출물을 지우고 감시 실행기로 다시 빌드한다.
# (Lake 5.0.0 에는 -j 가 없어서 run_budget.py 가 LEAN_NUM_THREADS=1 로 직렬화한다.)
cd "$(dirname "$0")"
tag="$1"; mod="$2"; shift 2
rel="${mod//./\/}"
rm -f ".lake/build/lib/lean/$rel".* ".lake/build/ir/$rel".* 2>/dev/null
PYTHONIOENCODING=utf-8 python run_budget.py --tag "$tag" "$@" -- lake build "$mod"
