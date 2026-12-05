#!/usr/bin/env python3
"""run_budget.py -- runs a build under a memory budget (used for the Lean builds of this repository).

What it does
  * Starts the command (normally: lake build <targets>) as a child process.
    The child's stdout / stderr go straight to file handles (no pipes are used).
  * Measures the summed resident memory of the child's process tree (lake and all the lean processes
    below it) at short intervals, and every 5 seconds writes one line with the elapsed time to a log
    file, flushing it at once.
  * If the summed memory exceeds the limit (default 11,264 MB = 11.0 GB), it kills the tree and
    records the reason in the log.
  * At the end it prints a summary with the peak memory (MB) and the total elapsed time (s).

Lake 5.0.0 has no -j option (`lake build -j 1` -> "unknown short option '-j'").  This runner therefore
puts LEAN_NUM_THREADS=1 into the child's environment.  Lake's build jobs and lean's asynchronous
theorem checking both run on the Lean task thread pool, so this value plays the role of -j 1.
The column nlean of the log (number of lean processes alive at the same time) shows whether the
build really ran serially.

Platforms
  * With psutil installed (python -m pip install psutil) it runs on Windows, Linux and macOS.
    "Memory" is the resident set size (on Windows: the working set).
  * Without psutil it reads /proc on Linux and falls back to `ps` on other POSIX systems.
    On Windows psutil is required.
  * The Lean toolchain is taken from ELAN_HOME (default: ~/.elan); if <ELAN_HOME>/bin exists it is put
    first on PATH.  Otherwise lake / lean must already be on PATH.

Examples
  python run_budget.py --tag weak -- lake build NoGo4 Weak4
  python run_budget.py --tag X --soft-seconds 600 --soft-mb 3000 -- lake build Strong4.P.E7_001
"""
import argparse, json, os, shutil, signal, subprocess, sys, time

try:
    import psutil
except ImportError:
    psutil = None

HARD_LIMIT_MB = 11264            # 11.0 GB.  The limit cannot be set higher than this.
MB = 1024.0 * 1024.0
WINDOWS = os.name == "nt"
LEAN_NAMES = ("lean", "lean.exe")


# ---------------------------------------------------------------- process tables
# A table maps pid -> (parent pid, resident bytes, process name, OS-recorded peak bytes or None).

def table_psutil(root):
    """The root process and all its descendants (processes that have already ended are skipped)."""
    out = {}
    try:
        procs = [root] + root.children(recursive=True)
    except (psutil.NoSuchProcess, psutil.AccessDenied):
        procs = []
    for p in procs:
        try:
            mi = p.memory_info()
            out[p.pid] = (None, mi.rss, p.name(), getattr(mi, "peak_wset", None))
        except (psutil.NoSuchProcess, psutil.AccessDenied):
            continue
    return out


def table_proc():
    """All processes, read from /proc (Linux)."""
    page = os.sysconf("SC_PAGE_SIZE")
    out = {}
    for d in os.listdir("/proc"):
        if not d.isdigit(): continue
        try:
            with open("/proc/%s/stat" % d, "rb") as f:
                s = f.read().decode("ascii", "replace")
            name = s[s.index("(") + 1:s.rindex(")")]
            rest = s[s.rindex(")") + 2:].split()          # rest[0] is field 3 (state)
            out[int(d)] = (int(rest[1]), int(rest[21]) * page, name, None)   # field 4 = ppid, field 24 = rss (pages)
        except (OSError, ValueError, IndexError):
            continue
    return out


def table_ps():
    """All processes, read from `ps` (POSIX systems without /proc, for example macOS)."""
    out = {}
    try:
        r = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss=,comm="], stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, universal_newlines=True)
    except OSError:
        return out
    for line in r.stdout.splitlines():
        t = line.split(None, 3)
        if len(t) < 4: continue
        try:
            out[int(t[0])] = (int(t[1]), int(t[2]) * 1024, os.path.basename(t[3].strip()), None)
        except ValueError:
            continue
    return out


def descendants(table, root_pid):
    """Restricts a table of all processes to root_pid and its descendants."""
    kids = {}
    for pid, (ppid, _, _, _) in table.items():
        kids.setdefault(ppid, []).append(pid)
    out, stack = {}, [root_pid]
    while stack:
        pid = stack.pop()
        if pid in out or pid not in table: continue
        out[pid] = table[pid]
        stack.extend(kids.get(pid, []))
    return out


class Sampler:
    def __init__(self, pid):
        self.pid = pid
        if psutil is not None:
            self.mode, self.root = "psutil", psutil.Process(pid)
        elif os.path.isdir("/proc/%d" % os.getpid()):
            self.mode = "/proc"
        elif not WINDOWS and shutil.which("ps"):
            self.mode = "ps"
        else:
            sys.exit("psutil is required on this platform: python -m pip install psutil")

    def sample(self, peaks):
        """Summed resident memory (MB), number of processes, number of lean processes.
        peaks: pid -> (name, peak MB of that process; the OS-recorded value where the OS provides one)."""
        if self.mode == "psutil": tab = table_psutil(self.root)
        elif self.mode == "/proc": tab = descendants(table_proc(), self.pid)
        else: tab = descendants(table_ps(), self.pid)
        total, nlean = 0, 0
        for pid, (_, rss, name, os_peak) in tab.items():
            total += rss
            if name.lower() in LEAN_NAMES: nlean += 1
            pk = (os_peak if os_peak is not None else rss) / MB
            old = peaks.get(pid)
            if old is None or pk > old[1]: peaks[pid] = (name, pk)
        return total / MB, len(tab), nlean, list(tab)


def kill_tree(child, pids, log):
    if WINDOWS:
        r = subprocess.run(["taskkill", "/F", "/T", "/PID", str(child.pid)],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        log("taskkill /F /T /PID %d -> exit %d" % (child.pid, r.returncode))
        return
    try:
        os.killpg(child.pid, signal.SIGKILL)      # the child was started as the leader of a new session
        log("killpg %d SIGKILL" % child.pid)
    except OSError as e:
        log("killpg %d failed: %s" % (child.pid, e))
    for pid in pids:                              # anything that left the process group
        try: os.kill(pid, signal.SIGKILL)
        except OSError: pass


def toolchain_env(threads):
    """Environment of the child: LEAN_NUM_THREADS, and <ELAN_HOME>/bin first on PATH if it exists."""
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = threads
    home = env.get("ELAN_HOME") or os.path.join(os.path.expanduser("~"), ".elan")
    bindir = os.path.join(home, "bin")
    if os.path.isdir(bindir):
        env["ELAN_HOME"] = home
        env["PATH"] = bindir + os.pathsep + env.get("PATH", "")
    return env


def main():
    ap = argparse.ArgumentParser(description="run a command under a memory budget")
    ap.add_argument("--tag", required=True, help="tag used in the names of the log files")
    ap.add_argument("--logdir", default="budget_logs")
    ap.add_argument("--limit-mb", type=float, default=HARD_LIMIT_MB,
                    help="limit on the summed memory of the tree (MB); the tree is killed above it.  At most %d" % HARD_LIMIT_MB)
    ap.add_argument("--interval", type=float, default=5.0, help="interval between log lines (s)")
    ap.add_argument("--poll", type=float, default=None,
                    help="interval between measurements (s); default 0.2 with psutil or /proc, 1.0 with ps")
    ap.add_argument("--soft-seconds", type=float, default=0, help="kill after this time (0 = never)")
    ap.add_argument("--soft-mb", type=float, default=0, help="a lower limit with the same meaning as --limit-mb (0 = none)")
    ap.add_argument("--threads", default="1", help="LEAN_NUM_THREADS for the child")
    ap.add_argument("cmd", nargs=argparse.REMAINDER, help="the command to run, after --")
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == "--" else a.cmd
    if not cmd: ap.error("no command to run")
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

    env = toolchain_env(a.threads)
    exe = shutil.which(cmd[0], path=env.get("PATH"))
    if exe is None:
        sys.exit("command not found: %s (set ELAN_HOME, or put lake / lean on PATH)" % cmd[0])
    cmd[0] = exe

    t0 = time.time()
    # stdout / stderr go straight to files.  No pipes.
    child = subprocess.Popen(cmd, cwd=here, env=env, stdin=subprocess.DEVNULL, stdout=f_out, stderr=f_err,
                             **({} if WINDOWS else {"start_new_session": True}))
    sampler = Sampler(child.pid)
    poll = a.poll if a.poll is not None else (1.0 if sampler.mode == "ps" else 0.2)
    log("# run_budget tag=%s limit_mb=%.0f interval=%.1fs poll=%.2fs LEAN_NUM_THREADS=%s sampler=%s" %
        (a.tag, limit, a.interval, poll, a.threads, sampler.mode))
    log("# cmd: " + " ".join(cmd))
    log("# start: " + time.strftime("%Y-%m-%d %H:%M:%S"))
    log("# elapsed_s  rss_mb  peak_rss_mb  nproc  nlean")

    peaks, peak, max_nlean, reason, last = {}, 0.0, 0, None, -1e9
    while True:
        rc = child.poll()
        el = time.time() - t0
        if rc is not None: break
        ws, n, nlean, pids = sampler.sample(peaks)
        peak = max(peak, ws); max_nlean = max(max_nlean, nlean)
        if el - last >= a.interval:
            log("%9.1f %8.1f %8.1f %4d %4d" % (el, ws, peak, n, nlean)); last = el
        if ws > limit:
            reason = "summed memory %.1f MB exceeds the limit %.0f MB" % (ws, limit)
        elif a.soft_seconds > 0 and el > a.soft_seconds:
            reason = "elapsed time %.1f s exceeds the limit %.1f s" % (el, a.soft_seconds)
        if reason:
            log("%9.1f %8.1f %8.1f %4d %4d" % (el, ws, peak, n, nlean))
            log("# ABORT: " + reason)
            kill_tree(child, pids, log)
            try: child.wait(timeout=30)
            except subprocess.TimeoutExpired: log("# warning: did not end within 30 s")
            rc = child.poll(); el = time.time() - t0
            break
        time.sleep(poll)
    f_out.close(); f_err.close()

    top = sorted(peaks.values(), key=lambda t: -t[1])[:1]
    proc_peak = top[0] if top else ("-", 0.0)
    summary = dict(tag=a.tag, exit=rc, aborted=bool(reason), reason=reason,
                   elapsed_s=round(el, 2), peak_tree_rss_mb=round(peak, 1),
                   peak_single_proc_rss_mb=round(proc_peak[1], 1), peak_single_proc=proc_peak[0],
                   max_concurrent_lean=max_nlean, limit_mb=limit, threads=a.threads, sampler=sampler.mode)
    log("# end: " + time.strftime("%Y-%m-%d %H:%M:%S"))
    log("# SUMMARY " + json.dumps(summary, ensure_ascii=False))
    f_log.close()
    try: sys.stdout.reconfigure(errors="replace")
    except Exception: pass
    print("[run_budget] %s: exit=%s  elapsed=%.2f s  peak tree RSS=%.1f MB  (largest single process: %s %.1f MB)  max concurrent lean=%d%s"
          % (a.tag, rc, el, peak, proc_peak[0], proc_peak[1], max_nlean, "  ABORTED: " + reason if reason else ""))
    return 3 if reason else (rc or 0)


if __name__ == "__main__":
    sys.exit(main())
