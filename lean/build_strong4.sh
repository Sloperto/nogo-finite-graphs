#!/bin/bash
# ./build_strong4.sh STAGE [STAGE ...]  -- builds the modules listed in strong4_stages/<STAGE>.txt, one stage
# after another, under run_budget.py.  It stops at the first stage that fails.  Run it again to resume:
# Lake skips the modules that are already built (incremental build).
# Environment:
#   ELAN_HOME  Lean toolchain directory (default: $HOME/.elan)
#   PYTHON     Python interpreter (default: python3, falling back to python)
#   SOFT_MB    soft memory limit in MB (default 3000); the hard limit is the 11,264 MB of run_budget.py
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}" PYTHONIOENCODING=utf-8
PYTHON="${PYTHON:-python3}"
"$PYTHON" -c "import sys" >/dev/null 2>&1 || PYTHON=python
cd "$(dirname "$0")" || exit 1
for s in "$@"; do
  if [ ! -f "strong4_stages/$s.txt" ]; then echo "unknown stage: $s"; exit 1; fi
  out=$("$PYTHON" run_budget.py --tag "s2b_$s" --soft-mb "${SOFT_MB:-3000}" --soft-seconds 0 --interval 5 -- \
        lake build $(cat "strong4_stages/$s.txt") | tail -1)
  echo "$out" | cut -c1-200
  if ! echo "$out" | grep -q "exit=0 "; then
    echo "STOP at $s"; grep -n "error" -A8 "budget_logs/s2b_$s.stdout.txt" | head -40; exit 1
  fi
done
echo "ALL DONE: $*"
