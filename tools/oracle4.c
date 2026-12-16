/* NoGo 4x4 independent verification oracle (NOT part of any hand proof).
 * Rules: Black first, no capture, no suicide, no pass, no legal move = loss.
 * Board index = r*4+c ; coordinate "a1": letter = column a..d, digit = row 1..4.
 * (Any D8 relabeling gives identical values, so the convention only matters
 *  for printing moves, never for W/L.)
 * Usage:
 *   oracle4                      -> prints global totals (regression check)
 *   oracle4 "Ba3 Wa1 Bb1 ..."    -> replays moves (checks turn & legality),
 *                                    prints value of the position and every legal move's value
 *                                    (a token is exactly three characters [BW][a-d][1-4];
 *                                     tokens are separated by blanks or commas)
 *   oracle4 --table FILE         -> 3^16 bytes, byte[id] = 0 not reachable, 1 WIN, 2 LOSE (side to move)
 *   oracle4 --dump FILE MAXRANK  -> 8-byte records, one per D8 orbit of reachable positions of rank <= MAXRANK:
 *                                    bytes 0-3 the position id (canonical = smallest over D8) as a
 *                                    little-endian 32-bit integer, byte 4 rank, byte 5 code (1 WIN,
 *                                    2 LOSE with a legal move, 3 LOSE without), byte 6 orbit size,
 *                                    byte 7 = 1 if the mover has a move after which the opponent has none
 * The position id is sum b[p] * 3^p over p = r*4+c, with b[p] = 0 empty, 1 Black, 2 White.
 * Exit status 1 on a bad token, an illegal move, or an I/O error.
 */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define N 16
static unsigned char *val; /* 3^16 : 0 unknown, 1 WIN(side to move), 2 LOSE, 3 invalid/unreached */
static int nb[N][4], nn[N];

static int pow3[N + 1];

static void decode(int id, int *b) { for (int i = 0; i < N; i++) { b[i] = id % 3; id /= 3; } }
static int encode(const int *b) { int id = 0; for (int i = N - 1; i >= 0; i--) id = id * 3 + b[i]; return id; }

/* every group has a liberty? */
static int valid(const int *b) {
    int seen[N] = {0}, st[N];
    for (int s = 0; s < N; s++) {
        if (!b[s] || seen[s]) continue;
        int sp = 0, lib = 0; st[sp++] = s; seen[s] = 1;
        while (sp) {
            int v = st[--sp];
            for (int k = 0; k < nn[v]; k++) {
                int u = nb[v][k];
                if (!b[u]) lib = 1;
                else if (b[u] == b[s] && !seen[u]) { seen[u] = 1; st[sp++] = u; }
            }
        }
        if (!lib) return 0;
    }
    return 1;
}

static int legal(int *b, int p, int color) {
    if (b[p]) return 0;
    b[p] = color; int ok = valid(b); b[p] = 0; return ok;
}

static int solve(int id) {
    if (val[id]) return val[id];
    int b[N]; decode(id, b);
    int nbk = 0, nw = 0;
    for (int i = 0; i < N; i++) { nbk += b[i] == 1; nw += b[i] == 2; }
    int color = (nbk == nw) ? 1 : 2;
    int res = 2;
    for (int p = 0; p < N; p++) {
        if (legal(b, p, color)) {
            if (solve(id + color * pow3[p]) == 2) { res = 1; break; }
        }
    }
    return val[id] = res;
}

static int parse_sq(const char *s) {
    int c = s[0] - 'a', r = s[1] - '1';
    if (c < 0 || c > 3 || r < 0 || r > 3) return -1;
    return r * 4 + c;
}
static int io_fail(const char *what, const char *path) { printf("I/O ERROR: cannot %s %s\n", what, path); return 1; }
static void sqname(int p, char *o) { o[0] = 'a' + p % 4; o[1] = '1' + p / 4; o[2] = 0; }

int main(int argc, char **argv) {
    pow3[0] = 1; for (int i = 1; i <= N; i++) pow3[i] = pow3[i - 1] * 3;
    for (int p = 0; p < N; p++) {
        int r = p / 4, c = p % 4; nn[p] = 0;
        if (r > 0) nb[p][nn[p]++] = p - 4;
        if (r < 3) nb[p][nn[p]++] = p + 4;
        if (c > 0) nb[p][nn[p]++] = p - 1;
        if (c < 3) nb[p][nn[p]++] = p + 1;
    }
    val = calloc(pow3[N], 1);
    if (!val) { printf("out of memory\n"); return 1; }
    int b[N] = {0};
    if (argc >= 2 && strcmp(argv[1], "--table") == 0) {
        /* --table out.bin : 3^16 bytes, byte[id] = 0 not in R, 1 WIN, 2 LOSE (side to move) */
        if (argc != 3) { printf("usage: oracle4 --table FILE\n"); return 1; }
        unsigned char *t = calloc(pow3[N], 1);
        if (!t) { printf("out of memory\n"); return 1; }
        for (int id = 0; id < pow3[N]; id++) {
            int bb[N]; decode(id, bb); int x = 0, y = 0;
            for (int i = 0; i < N; i++) { x += bb[i] == 1; y += bb[i] == 2; }
            if ((x == y || x == y + 1) && valid(bb)) t[id] = (unsigned char)solve(id);
        }
        FILE *f = fopen(argv[2], "wb");
        if (!f) return io_fail("open", argv[2]);
        if (fwrite(t, 1, (size_t)pow3[N], f) != (size_t)pow3[N]) { fclose(f); return io_fail("write", argv[2]); }
        if (fclose(f) != 0) return io_fail("close", argv[2]);
        printf("table written\n");
        return 0;
    }
    if (argc >= 2 && strcmp(argv[1], "--dump") == 0) {
        if (argc != 4) { printf("usage: oracle4 --dump FILE MAXRANK\n"); return 1; }
        /* --dump out.bin maxrank : one record per D8 orbit of R with rank<=maxrank
         * record = int32 id(canonical=min) , uint8 rank, uint8 code(1 W,2 L nonterminal,3 L terminal),
         *          uint8 orbit_size, uint8 oneply(mover has a legal move to a terminal child) */
        char *end = NULL;
        errno = 0;
        long mr = strtol(argv[3], &end, 10);
        if (argv[3][0] == '\0' || *end != '\0' || errno != 0 || mr < 0 || mr > N) {
            printf("BAD MAXRANK %s\n", argv[3]); return 1;
        }
        int maxrank = (int)mr;
        int perm[8][N];
        for (int g = 0; g < 8; g++) for (int p = 0; p < N; p++) {
            int r = p / 4, c = p % 4, rr, cc;
            if (g & 4) { int t = r; r = c; c = t; }
            rr = (g & 1) ? 3 - r : r; cc = (g & 2) ? 3 - c : c;
            perm[g][p] = rr * 4 + cc;
        }
        FILE *f = fopen(argv[2], "wb");
        if (!f) return io_fail("open", argv[2]);
        long cnt = 0;
        for (int id = 0; id < pow3[N]; id++) {
            int bb[N]; decode(id, bb); int x = 0, y = 0;
            for (int i = 0; i < N; i++) { x += bb[i] == 1; y += bb[i] == 2; }
            if (x + y > maxrank || !(x == y || x == y + 1) || !valid(bb)) continue;
            int imgs[8], mn = id;
            for (int g = 0; g < 8; g++) { int t = 0; for (int p = 0; p < N; p++) t += bb[p] * pow3[perm[g][p]]; imgs[g] = t; if (t < mn) mn = t; }
            if (mn != id) continue;
            int distinct = 0;
            for (int g = 0; g < 8; g++) { int dup = 0; for (int h = 0; h < g; h++) if (imgs[h] == imgs[g]) dup = 1; distinct += !dup; }
            int color = (x == y) ? 1 : 2, anylegal = 0, oneply = 0;
            for (int p = 0; p < N; p++) if (legal(bb, p, color)) {
                anylegal = 1; int cid = id + color * pow3[p];
                int cb[N]; decode(cid, cb); int opp = 3 - color, oppleg = 0;
                for (int q = 0; q < N && !oppleg; q++) if (legal(cb, q, opp)) oppleg = 1;
                if (!oppleg) oneply = 1;
            }
            int v = solve(id);
            unsigned char rec[8]; uint32_t uid = (uint32_t)id;
            rec[0] = uid & 0xff; rec[1] = (uid >> 8) & 0xff; rec[2] = (uid >> 16) & 0xff; rec[3] = (uid >> 24) & 0xff;
            rec[4] = x + y; rec[5] = v == 1 ? 1 : (anylegal ? 2 : 3); rec[6] = distinct; rec[7] = oneply;
            if (fwrite(rec, 1, 8, f) != 8) { fclose(f); return io_fail("write", argv[2]); }
            cnt++;
        }
        if (fclose(f) != 0) return io_fail("close", argv[2]);
        printf("orbits dumped: %ld\n", cnt);
        return 0;
    }
    if (argc < 2) {
        /* R = valid placements with b==w or b==w+1 (reachability characterization) */
        long R = 0, W = 0;
        for (int id = 0; id < pow3[N]; id++) {
            int bb[N]; decode(id, bb); int x = 0, y = 0;
            for (int i = 0; i < N; i++) { x += bb[i] == 1; y += bb[i] == 2; }
            if ((x == y || x == y + 1) && valid(bb)) { R++; if (solve(id) == 1) W++; }
        }
        printf("R=%ld W=%ld L=%ld root=%s\n", R, W, R - W, solve(0) == 1 ? "WIN" : "LOSE");
        return 0;
    }
    /* replay: every argument is split at blanks and commas; each token is exactly [BW][a-d][1-4] */
    int turn = 1;
    for (int i = 1; i < argc; i++) {
        const char *s = argv[i];
        while (*s) {
            char t[8]; size_t len;
            s += strspn(s, " ,");
            len = strcspn(s, " ,");
            if (len == 0) break;
            if (len != 3) { printf("BAD TOKEN %.*s\n", (int)(len > 40 ? 40 : len), s); return 1; }
            memcpy(t, s, 3); t[3] = 0; s += len;
            int color = t[0] == 'B' ? 1 : t[0] == 'W' ? 2 : 0;
            int p = parse_sq(t + 1);
            if (!color || p < 0) { printf("BAD TOKEN %s\n", t); return 1; }
            if (color != turn) { printf("WRONG TURN at %s\n", t); return 1; }
            if (!legal(b, p, color)) { printf("ILLEGAL MOVE %s\n", t); return 1; }
            b[p] = color; turn = 3 - turn;
        }
    }
    int id = encode(b);
    int v = solve(id);
    printf("board (row4 top):\n");
    for (int r = 3; r >= 0; r--) { printf(" %d ", r + 1); for (int c = 0; c < 4; c++) printf("%c", ".BW"[b[r * 4 + c]]); printf("\n"); }
    printf("    abcd\nto move: %s  value: %s\n", turn == 1 ? "Black" : "White", v == 1 ? "WIN" : "LOSE");
    printf("moves (action value for mover):");
    int any = 0;
    for (int p = 0; p < N; p++) if (legal(b, p, turn)) {
        char s[3]; sqname(p, s); any = 1;
        printf(" %s=%s", s, solve(id + turn * pow3[p]) == 2 ? "WIN" : "LOSE");
    }
    if (!any) printf(" (none: terminal)");
    printf("\n");
    return 0;
}
