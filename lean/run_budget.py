#!/usr/bin/env python3
"""run_budget.py -- 메모리 감시 실행기 (Lean 형식 검증 Stage 0).

하는 일
  * 명령(기본: lake build <대상>)을 자식 프로세스로 띄운다.
    자식의 stdout / stderr 는 파일 핸들로 직접 보낸다 (파이프를 쓰지 않는다).
  * 자식 프로세스 트리(lake.exe 와 그 아래 lean.exe 등 전부)의 합산 Working Set 을 짧은 간격으로 재고,
    5초마다 경과 시간과 함께 로그 파일에 한 줄씩 써서 바로 flush 한다.
  * 합산 Working Set 이 한도(기본 11,264 MB = 11.0 GB)를 넘으면 `taskkill /F /T` 로 트리를 죽이고
    중단 사유를 로그에 남긴다.
  * 끝나면 피크 Working Set(MB)과 총 경과 시간(초)을 요약해 출력한다.

Lake 5.0.0 에는 -j 옵션이 없다 (`lake build -j 1` -> "unknown short option '-j'").
그래서 이 실행기는 자식 환경에 LEAN_NUM_THREADS=1 을 넣는다. Lake 의 빌드 작업과 lean 의 비동기
정리 검사는 모두 Lean 작업 스레드 풀 위에서 돌므로, 이 값이 -j 1 의 역할을 한다.
로그의 nlean 열(동시에 살아 있는 lean.exe 수)로 직렬 실행 여부를 확인할 수 있다.

사용 예
  python run_budget.py --tag B1_n1 -- lake build Bench.B1_n1
  python run_budget.py --tag X --soft-seconds 15 --soft-mb 2048 -- lake build Bench.X
"""
import argparse, json, os, subprocess, sys, time

try:
    import psutil
except ImportError:
    sys.exit("psutil 이 필요하다: python -m pip install psutil")

HARD_LIMIT_MB = 11264            # 11.0 GB. 이 값보다 높게는 설정할 수 없다.
ELAN_HOME = r"D:\TOOLS\elan"
ELAN_BIN = r"D:\TOOLS\elan\bin"
MB = 1024.0 * 1024.0


def tree(root):
    """root 와 그 자손 프로세스 전부 (이미 끝난 것은 건너뛴다)."""
    try:
        procs = [root] + root.children(recursive=True)
    except (psutil.NoSuchProcess, psutil.AccessDenied):
        procs = []
    return procs


def sample(root, peaks):
    """합산 Working Set(MB), 프로세스 수, lean.exe 수.  peaks: pid -> (이름, OS 가 기록한 그 프로세스의 피크 WS MB)."""
    total, n, nlean = 0, 0, 0
    for p in tree(root):
        try:
            mi = p.memory_info()
            name = p.name()
        except (psutil.NoSuchProcess, psutil.AccessDenied):
            continue
        total += mi.rss
        n += 1
        if name.lower() == "lean.exe": nlean += 1
        pk = getattr(mi, "peak_wset", mi.rss)
        old = peaks.get(p.pid)
        if old is None or pk > old[1] * MB: peaks[p.pid] = (name, pk / MB)
    return total / MB, n, nlean


def kill_tree(pid, log):
    r = subprocess.run(["taskkill", "/F", "/T", "/PID", str(pid)],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    log("taskkill /F /T /PID %d -> exit %d" % (pid, r.returncode))


def main():
    ap = argparse.ArgumentParser(description="메모리 감시 실행기")
    ap.add_argument("--tag", required=True, help="로그 파일 이름에 쓸 꼬리표")
    ap.add_argument("--logdir", default="budget_logs")
    ap.add_argument("--limit-mb", type=float, default=HARD_LIMIT_MB,
                    help="합산 Working Set 한도(MB). 넘으면 트리를 죽인다. 최대 %d" % HARD_LIMIT_MB)
    ap.add_argument("--interval", type=float, default=5.0, help="로그 기록 간격(초)")
    ap.add_argument("--poll", type=float, default=0.2, help="측정 간격(초)")
    ap.add_argument("--soft-seconds", type=float, default=0, help="이 시간을 넘으면 죽인다 (0 = 없음)")
    ap.add_argument("--soft-mb", type=float, default=0, help="--limit-mb 와 같은 뜻의 더 낮은 한도 (0 = 없음)")
    ap.add_argument("--threads", default="1", help="자식에 넣을 LEAN_NUM_THREADS")
    ap.add_argument("cmd", nargs=argparse.REMAINDER, help="-- 뒤에 실행할 명령")
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == "--" else a.cmd
    if not cmd: ap.error("실행할 명령이 없다")
    limit = min(a.limit_mb, HARD_LIMIT_MB)
    if a.soft_mb > 0: limit = min(limit, a.soft_mb)

    here = os.path.dirname(os.path.abspath(__file__))
    logdir = os.path.join(here, a.logdir)
    os.makedirs(logdir, exist_ok=True)
    f_out = open(os.path.join(logdir, a.tag + ".stdout.txt"), "wb")
    f_err = open(os.path.join(logdir, a.tag + ".stderr.txt"), "wb")
    f_log = open(os.path.join(logdir, a.tag + ".mem.log"), "w", encoding="utf-8", newline="\n")

    def log(msg):
        f_log.write(msg + "\n"); f_log.flush(); os.fsync(f_log.fileno())

    env = dict(os.environ)
    env["ELAN_HOME"] = ELAN_HOME
    env["LEAN_NUM_THREADS"] = a.threads
    env["PATH"] = ELAN_BIN + os.pathsep + env.get("PATH", "")
    if cmd[0].lower() in ("lake", "lake.exe", "lean", "lean.exe"):
        cmd[0] = os.path.join(ELAN_BIN, cmd[0] if cmd[0].lower().endswith(".exe") else cmd[0] + ".exe")

    log("# run_budget tag=%s limit_mb=%.0f interval=%.1fs poll=%.2fs LEAN_NUM_THREADS=%s" %
        (a.tag, limit, a.interval, a.poll, a.threads))
    log("# cmd: " + " ".join(cmd))
    log("# start: " + time.strftime("%Y-%m-%d %H:%M:%S"))
    log("# elapsed_s  ws_mb  peak_ws_mb  nproc  nlean")

    t0 = time.time()
    # stdout / stderr 는 파일로 직접 보낸다.  파이프는 쓰지 않는다.
    child = subprocess.Popen(cmd, cwd=here, env=env, stdin=subprocess.DEVNULL, stdout=f_out, stderr=f_err)
    root = psutil.Process(child.pid)
    peaks, peak, max_nlean, reason, last = {}, 0.0, 0, None, -1e9
    while True:
        rc = child.poll()
        el = time.time() - t0
        if rc is not None: break
        ws, n, nlean = sample(root, peaks)
        peak = max(peak, ws); max_nlean = max(max_nlean, nlean)
        if el - last >= a.interval:
            log("%9.1f %8.1f %8.1f %4d %4d" % (el, ws, peak, n, nlean)); last = el
        if ws > limit:
            reason = "합산 Working Set %.1f MB 가 한도 %.0f MB 를 넘음" % (ws, limit)
        elif a.soft_seconds > 0 and el > a.soft_seconds:
            reason = "경과 시간 %.1f s 가 한도 %.1f s 를 넘음" % (el, a.soft_seconds)
        if reason:
            log("%9.1f %8.1f %8.1f %4d %4d" % (el, ws, peak, n, nlean))
            log("# ABORT: " + reason)
            kill_tree(child.pid, log)
            try: child.wait(timeout=30)
            except subprocess.TimeoutExpired: log("# 경고: 30초 안에 끝나지 않음")
            rc = child.poll(); el = time.time() - t0
            break
        time.sleep(a.poll)
    f_out.close(); f_err.close()

    top = sorted(peaks.values(), key=lambda t: -t[1])[:1]
    proc_peak = top[0] if top else ("-", 0.0)
    summary = dict(tag=a.tag, exit=rc, aborted=bool(reason), reason=reason,
                   elapsed_s=round(el, 2), peak_tree_ws_mb=round(peak, 1),
                   peak_single_proc_ws_mb=round(proc_peak[1], 1), peak_single_proc=proc_peak[0],
                   max_concurrent_lean=max_nlean, limit_mb=limit, threads=a.threads)
    log("# end: " + time.strftime("%Y-%m-%d %H:%M:%S"))
    log("# SUMMARY " + json.dumps(summary, ensure_ascii=False))
    f_log.close()
    try: sys.stdout.reconfigure(errors="replace")
    except Exception: pass
    print("[run_budget] %s: exit=%s  elapsed=%.2f s  peak tree WS=%.1f MB  (largest single process: %s %.1f MB)  max concurrent lean.exe=%d%s"
          % (a.tag, rc, el, peak, proc_peak[0], proc_peak[1], max_nlean, "  ABORTED: " + reason if reason else ""))
    return 3 if reason else (rc or 0)


if __name__ == "__main__":
    sys.exit(main())
