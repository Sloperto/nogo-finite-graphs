"""mutation_test.py -- mutation test: does verify_strong4 really reject wrong certificates?

Copies of certificate.txt with one change each are passed to the verifier.  A mutation counts as rejected
only if the verifier exits with status 1, prints at least one "ERROR" line and ends with its own marker
"RESULT: FAIL".  The script exits with status 0 exactly when all 24 mutations are rejected.
The solver's table is not used.  Losing moves are chosen from the certificate itself (the child is a W node)
or with the T6 implementation of the weak-solution verifier.
Usage: python mutation_test.py        (verify_strong4.exe or verify_strong4 must be in the same directory)
"""
import os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "weak4_white_win"))
import verify_weak4 as V                      # borrowed: board notation, legal moves, D8 representative, the (Python) T6 implementation
EXE = next(p for p in (os.path.join(HERE, "verify_strong4.exe"), os.path.join(HERE, "verify_strong4")) if os.path.exists(p))
lines = open(os.path.join(HERE, "certificate.txt"), encoding="utf-8").read().rstrip("\n").split("\n")
body = [i for i, l in enumerate(lines) if l and not l.startswith("#")]
def fields(i):
    t = lines[i].split()
    return int(t[0]), t[1], t[3], (t[4] if len(t) > 4 else None)
cert = {}
for i in body:
    r, b, kind, mv = fields(i); cert[V.parse_board(b)] = (kind, i)

def run_bytes(data, label):
    f = tempfile.NamedTemporaryFile("wb", suffix=".txt", delete=False); f.write(data); f.close()
    r = subprocess.run([EXE, f.name], capture_output=True, text=True)
    os.unlink(f.name)
    out = r.stdout.split("\n")
    first = next((l for l in out if l.startswith("ERROR")), "")
    rejected = r.returncode == 1 and first != "" and any(l.strip() == "RESULT: FAIL" for l in out)
    verdict = "rejected" if rejected else ("ACCEPTED(!)" if r.returncode == 0 else "NO CONTROLLED REJECTION(!)")
    print("%-50s -> %s | %s" % (label, verdict, first[:120]), flush=True)
    return rejected
def run(mut, label):
    return run_bytes(("\n".join(mut) + "\n").encode("utf-8"), label)
def child(bm, wm, r, p): return (bm | 1 << p, wm) if r % 2 == 0 else (bm, wm | 1 << p)
def line_of(r, bm, wm, tail): return "%d %s -> %s" % (r, V.show(bm, wm), tail)
ok = True
rng = random.Random(4)

# 1. W move replaced by a legal losing move (the child is a W node of the certificate)
for i in body:
    r, b, kind, mv = fields(i)
    if kind == "W" and r <= 5:
        bm, wm = V.parse_board(b)
        alt = next((p for p in V.legal_moves(bm, wm, r % 2) if p != V.unsq(mv) and cert.get(V.canonical(*child(bm, wm, r, p)), ("",))[0] == "W"), None)
        if alt is not None:
            m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(alt)); ok &= run(m, "1  W move -> losing move (child is a W node)"); break
# 2. W move replaced by a legal losing move (the child is a T6 terminal, rank 7)
for i in body:
    r, b, kind, mv = fields(i)
    if kind == "W" and r == 7:
        bm, wm = V.parse_board(b)
        alt = next((p for p in V.legal_moves(bm, wm, 1) if p != V.unsq(mv)
                    and not V.t6_mover_loses(V.signature(bm, wm | 1 << p, 0))), None)
        if alt is not None:
            m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(alt)); ok &= run(m, "2  W move -> losing move (child is a T6 terminal)"); break
# 3. move on an occupied point
i = body[3000]; r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
occ = next(p for p in range(16) if (bm | wm) >> p & 1)
m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(occ)); ok &= run(m, "3  W move on an occupied point")
# 4. L changed to W (low rank), 5. L changed to W (rank 7)
for want, label in ((4, "4  L -> W (rank 4 node)"), (7, "5  L -> W (rank 7 node, T6 children)")):
    i = next(i for i in body if fields(i)[0] == want and fields(i)[2] == "L")
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    m = lines[:]; m[i] = line_of(r, bm, wm, "W " + V.sq(V.legal_moves(bm, wm, r % 2)[0])); ok &= run(m, label)
# 6. W changed to L (low rank), 7. W changed to L (rank 7)
for want, label in ((3, "6  W -> L (rank 3 node)"), (7, "7  W -> L (rank 7 node)")):
    i = next(i for i in body if fields(i)[0] == want and fields(i)[2] == "W")
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    m = lines[:]; m[i] = line_of(r, bm, wm, "L"); ok &= run(m, label)
# 8. node deleted (rank 7), 9. node deleted (rank 3), 10. root deleted
for want, label in ((7, "8  delete a rank 7 node"), (3, "9  delete a rank 3 node"), (0, "10 delete the root line")):
    i = next(i for i in body if fields(i)[0] == want)
    m = lines[:]; del m[i]; ok &= run(m, label)
# 11. insert an invalid board (a white stone without liberty)
ok &= run(lines + ["3 ..../..../B.../WB.. -> L"], "11 insert an invalid board (group without liberty)")
# 12. insert a board with a wrong stone balance (3 black, 1 white)
ok &= run(lines + ["4 ..../..../..B./WB.B -> L"], "12 insert an unbalanced board (3 black, 1 white)")
# 13. insert an image that is not the D8 representative
for i in body:
    r, b, kind, mv = fields(i); bm, wm = V.parse_board(b)
    img = next(((V.image(p, bm), V.image(p, wm)) for p in V.D8 if (V.image(p, bm), V.image(p, wm)) != (bm, wm)), None)
    if img and r >= 4:
        ok &= run(lines + [line_of(r, img[0], img[1], "L")], "13 insert a non-representative D8 image"); break
# 14. insert a reachable position with |A| <= 8 (domain of T6)
while True:
    cells = rng.sample(range(16), 7); bm = sum(1 << p for p in cells[:4]); wm = sum(1 << p for p in cells[4:])
    if not V.valid(bm, wm): continue
    bm, wm = V.canonical(bm, wm)
    if len(set(V.legal_moves(bm, wm, 0)) | set(V.legal_moves(bm, wm, 1))) <= 8: break
ok &= run(lines + [line_of(7, bm, wm, "L")], "14 insert a rank 7 board with |A| <= 8")
# 15. duplicate line
ok &= run(lines + [lines[body[100]]], "15 duplicate line")
# 16-19. format errors
i = next(i for i in body if fields(i)[2] == "W")
for bad, label in ((lines[i][:-2] + "e5", "16 coordinate e5"), (lines[i][:-1], "17 one-letter coordinate"),
                   (lines[i].replace(" -> W ", " -> X "), "18 unknown tag X"), (lines[i] + " ", "19 trailing blank")):
    m = lines[:]; m[i] = bad; ok &= run(m, label)
# 20. rank digit altered
i = body[5000]; m = lines[:]; m[i] = str((int(lines[i][0]) + 1) % 8) + lines[i][1:]; ok &= run(m, "20 wrong rank digit")
# 21. root entry embedded after 255 bytes of a '#' comment line
iroot = next(i for i in body if fields(i)[0] == 0)
m = lines[:]; m[iroot] = "#" + "x" * 254 + lines[iroot]; ok &= run(m, "21 root embedded in overlong comment")
# 22. embedded NUL followed by garbage suffix on an entry line
m = lines[:]; m[body[1]] = lines[body[1]] + "\x00BAD"; ok &= run(m, "22 embedded NUL suffix on entry line")
# 23. overlong entry line (> 255 bytes)
m = lines[:]; m[body[1]] = lines[body[1]] + " " * 240; ok &= run(m, "23 overlong entry line (> 255 bytes)")
# 24. malformed final line without trailing newline
ok &= run_bytes(("\n".join(lines) + "\nMALFORMED_EOF").encode("utf-8"), "24 malformed unterminated final line")
print("all mutations rejected:", ok)
sys.exit(0 if ok else 1)
