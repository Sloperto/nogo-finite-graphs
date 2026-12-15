"""mutation_test.py -- mutation test: does the verifier really reject wrong certificates?

Copies of certificate.txt with one change each are passed to verify_weak4.py.  A mutation counts as
rejected only if the verifier exits with status 1, prints at least one "error:" line and ends with its
own marker "result: FAIL (".  A crash (for example a Python traceback) does not count.  The solver's
table is not used (the losing move is chosen with the verifier's own T6 evaluation).
Usage: python mutation_test.py        (exit status 0 exactly when all fifteen mutations are rejected)
"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import verify_weak4 as V
lines = open(os.path.join(HERE, "certificate.txt"), encoding="utf-8").read().split("\n")
body = [i for i, l in enumerate(lines) if l and not l.startswith("#")]
def fields(i):
    head, tail = lines[i].split("|"); name, rk, board, _, mv = head.split()
    return name, int(rk[1:]), board, mv, tail.split()
def run_bytes(data, label):
    f = tempfile.NamedTemporaryFile("wb", suffix=".txt", delete=False); f.write(data); f.close()
    r = subprocess.run([sys.executable, os.path.join(HERE, "verify_weak4.py"), f.name], capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=dict(os.environ, PYTHONIOENCODING="utf-8"))
    os.unlink(f.name)
    out = r.stdout.split("\n")
    first = next((l for l in out if l.startswith("error:")), "")
    rejected = (r.returncode == 1 and first != "" and any(l.startswith("result: FAIL (") for l in out)
                and "Traceback" not in r.stderr)
    verdict = "rejected" if rejected else ("ACCEPTED (!)" if r.returncode == 0 else "NO CONTROLLED REJECTION (!)")
    print("%-52s -> %s | %s" % (label, verdict, first[:110]))
    return rejected
def run(mut, label):
    return run_bytes("\n".join(mut).encode("utf-8"), label)
ok = True
# 1. replace the White move of a rank-7 node by a legal losing move
for i in body:
    name, r, board, mv, tail = fields(i)
    if r == 7 and tail == ["T6"]:
        bm, wm = V.parse_board(board)
        alt = next((p for p in V.legal_moves(bm, wm, 1) if p != V.unsq(mv)
                    and not V.t6_mover_loses(V.signature(bm, wm | 1 << p, 0))), None)
        if alt is not None:
            m = lines[:]; m[i] = lines[i].replace("-> " + mv, "-> " + V.sq(alt)); ok &= run(m, "1 White move replaced by a losing move (" + name + ")"); break
# 2. illegal White move
name, r, board, mv, tail = fields(body[5]); bm, wm = V.parse_board(board)
bad = next(p for p in range(16) if (bm | wm) >> p & 1)
m = lines[:]; m[body[5]] = lines[body[5]].replace("-> " + mv, "-> " + V.sq(bad)); ok &= run(m, "2 White move on an occupied point (" + name + ")")
# 3. delete one node line
m = lines[:]; del m[body[400]]; ok &= run(m, "3 one node line deleted")
# 4. remove one Black reply from the list
i = next(i for i in body if len(fields(i)[4]) > 3)
name, r, board, mv, tail = fields(i)
m = lines[:]; m[i] = lines[i].replace(" " + tail[1], "", 1); ok &= run(m, "4 one Black reply omitted (" + name + ")")
# 5. redirect the target of a reply to another node
tgt = next(t for t in tail if ">N" in t); other = "N0900" if not tgt.endswith("N0900") else "N0901"
m = lines[:]; m[i] = lines[i].replace(tgt, tgt.split(">")[0] + ">" + other, 1); ok &= run(m, "5 target of a reply swapped (" + name + ")")
# 6. claim that an expanded node is a T6 terminal as a whole
m = lines[:]; m[i] = lines[i].split("|")[0] + "| T6"; ok &= run(m, "6 board with |A| > 8 claimed as a T6 terminal (" + name + ")")
# 7. claim that a reply leading to a node is a T6 terminal
m = lines[:]; m[i] = lines[i].replace(tgt, tgt.split(">")[0] + ">T6", 1); ok &= run(m, "7 position after a reply claimed as T6 (" + name + ")")
# 8. claim T5.2 for a board that is not a T5.2 terminal
m = lines[:]; m[i] = lines[i].split("|")[0] + "| T5.2:rot180"; ok &= run(m, "8 claimed as a T5.2 terminal (" + name + ")")
# 9. delete a rank-1 node (exhaustiveness at the root)
m = lines[:]; del m[body[0]]; ok &= run(m, "9 rank-1 node deleted")
# 10. tamper with a rank label
m = lines[:]; m[body[40]] = lines[body[40]].replace(" r5 ", " r3 ", 1) if " r5 " in lines[body[40]] else lines[body[40]].replace(" r3 ", " r5 ", 1); ok &= run(m, "10 rank label altered")
# 11. malformed coordinate suffix (d4BAD)
i0 = body[0]; name0, r0, b0, mv0, tail0 = fields(i0)
m = lines[:]; m[i0] = lines[i0].replace("-> " + mv0 + " |", "-> " + mv0 + "BAD |", 1); ok &= run(m, "11 malformed coordinate suffix (" + name0 + ")")
# 12. conflicting duplicate Black reply key (b1>NO_SUCH_NODE b1>N...)
rep0 = tail0[0]; sq0 = rep0.split(">")[0]
m = lines[:]; m[i0] = lines[i0].replace("| " + rep0, "| " + sq0 + ">NO_SUCH_NODE " + rep0, 1); ok &= run(m, "12 conflicting duplicate reply (" + name0 + ")")
# 13. duplicate node name with a different board
m = lines[:]; m.append(lines[body[1]].replace(fields(body[1])[0], name0, 1)); ok &= run(m, "13 duplicate node name (" + name0 + ")")
# 14. embedded NUL byte
m = lines[:]; m[i0] = lines[i0] + "\x00BAD"; ok &= run(m, "14 embedded NUL byte (" + name0 + ")")
# 15. invalid UTF-8 byte (0xff) at the start of the file
ok &= run_bytes(b"\xff" + "\n".join(lines).encode("utf-8"), "15 invalid UTF-8 byte (0xff)")
print("all mutations rejected:", ok)
sys.exit(0 if ok else 1)
