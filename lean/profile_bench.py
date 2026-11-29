#!/usr/bin/env python3
"""profile_bench.py -- 벤치 모듈을 감시 실행기 아래에서 `lean -D profiler=true` 로 한 번 더 돌려
정리별 커널 검사 시간("type checking took ...")을 모은다.  lake build 의 벽시계 시간은 프로세스 기동과
모듈 불러오기를 포함하므로, 항목당 시간은 이 값이 더 정확하다.

  python profile_bench.py B1_n50 B2_n12 ...
"""
import os, re, statistics, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
UNIT = {"ms": 1.0, "s": 1000.0}


def run(mod):
    tag = "prof_" + mod
    subprocess.run([sys.executable, os.path.join(HERE, "run_budget.py"), "--tag", tag, "--poll", "0.05",
                    "--interval", "1", "--", "lake", "env", "lean", "-D", "profiler=true",
                    "-D", "profiler.threshold=0", os.path.join("Bench", mod + ".lean")],
                   cwd=HERE, stdout=subprocess.DEVNULL, check=False)
    text = open(os.path.join(HERE, "budget_logs", tag + ".stdout.txt"), encoding="utf-8", errors="replace").read()
    ts = [float(v) * UNIT[u] for v, u in re.findall(r"type checking took ([0-9.]+)(ms|s)\b", text)]
    # `by decide +kernel` 은 정리 하나에 선언 둘(커널이 계산하는 보조 정리 + 그것을 가리키는 본 정리)을 만든다.
    # 둘을 묶어 정리 하나의 시간으로 센다.
    return [a + b for a, b in zip(ts[0::2], ts[1::2])] if len(ts) % 2 == 0 else ts


if __name__ == "__main__":
    print("%-12s %5s %10s %9s %9s %9s %9s" % ("module", "n", "sum_ms", "mean_ms", "min_ms", "median", "max_ms"))
    for mod in sys.argv[1:]:
        ts = run(mod)
        if not ts: print("%-12s (no data)" % mod); continue
        print("%-12s %5d %10.1f %9.2f %9.2f %9.2f %9.2f" % (mod, len(ts), sum(ts), sum(ts) / len(ts), min(ts),
                                                            statistics.median(ts), max(ts)))
