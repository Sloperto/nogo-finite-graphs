#!/bin/bash
# ./dev.sh MODULE [줄 수]  -- 감시 실행기 아래에서 한 모듈을 빌드하고 오류를 보여 준다 (낮은 메모리 한도).
m="$1"; n="${2:-60}"; tag="dev_${m//./_}"
PYTHONIOENCODING=utf-8 python run_budget.py --tag "$tag" --soft-mb 3000 --soft-seconds 400 --poll 0.05 -- lake build "$m" | cut -c1-150
grep -v "^✔\|^Build completed\|^⚠\|^trace: \|^Some required\|^- NoGo4" "budget_logs/$tag.stdout.txt" | head -"$n"
