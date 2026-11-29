#!/bin/bash
# ./build_strong4.sh 단계 [단계 ...]  -- strong4_stages/<단계>.txt 의 모듈을 run_budget.py 아래에서 차례로 빌드한다.
# 단계 하나가 실패하면 멈춘다.  다시 돌리면 Lake 가 끝난 모듈을 건너뛴다 (증분 빌드).
# 환경: SOFT_MB (기본 3000) = 소프트 메모리 한도, 하드 한도는 run_budget.py 의 11,264 MB.
export ELAN_HOME='D:\TOOLS\elan' PYTHONIOENCODING=utf-8
cd "$(dirname "$0")"
for s in "$@"; do
  out=$(python run_budget.py --tag "s2b_$s" --soft-mb "${SOFT_MB:-3000}" --soft-seconds 0 --interval 5 -- \
        lake build $(cat "strong4_stages/$s.txt") | tail -1)
  echo "$out" | cut -c1-200
  if ! echo "$out" | grep -q "exit=0 "; then
    echo "STOP at $s"; grep -n "error" -A8 "budget_logs/s2b_$s.stdout.txt" | head -40; exit 1
  fi
done
echo "ALL DONE: $*"
