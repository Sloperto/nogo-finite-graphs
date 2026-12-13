/* verify_strong4.c -- independent verifier of the certificate for the strong solution of 4x4 NoGo
 * (a single file of standard C).
 *
 * Certificate (certificate.txt): the value of every D8 representative with |A| >= 9 among the
 * positions of rank 0-7 that are reachable from the empty board.
 *     <rank> <board> -> W <move>   the mover wins.  <move> is legal, and in its child the opponent (the next mover) loses.
 *     <rank> <board> -> L          the mover loses.  In the child of every legal move the opponent wins.
 *   board: row 4 (top)/row 3/row 2/row 1 (bottom), each row from column a to d.  'B' Black, 'W' White,
 *   '.' vacancy.  The coordinate a1 is column a, row 1.
 *
 * This verifier
 *   - uses neither the solver's table of values (values_3pow16.bin), nor any code in tools/, nor any external library;
 *   - performs no game-tree search (minimax).  The value of a child is either the value written in the
 *     certificate or the value given by T6.
 * (T2, T3, T4, T6 are working labels of the project; T6 is Theorem 3.14 of the paper, the rule for at most
 * eight active vacancies.  Appendix B of the paper relates the labels to its statements.)
 *
 * Checks (same numbering as README.md)
 *   1. Strict parsing: format, two-character coordinates (a1-d4), duplicate boards.
 *   2. Completeness of the reachable set: all D8 representatives reachable from the empty board by legal
 *      moves up to rank 7 are enumerated directly (forward enumeration, no value judgement), and every one
 *      with |A| >= 9 must be in the certificate.  Every board of the certificate must be in the enumeration.
 *   3. Consistency of the positions: valid board, number of stones = rank, correct side to move,
 *      D8 representative, |A| >= 9.
 *   4. Certification of the values:
 *        W v -- v is legal; the child is an L node of the certificate, or (|A| <= 8) the mover loses by T6.
 *        L   -- the child of every legal move is a W node of the certificate, or (|A| <= 8) the mover wins by T6.
 *      T6 is a bottom-up set computation that reads only the signature Sigma8+ (T6, sections 1-4).  At levels 1-3
 *      the closed form of T4 and the shadow form V_k \ shadow(L_{k-1}) are cross-checked to be the same set every time.
 *   5. Acyclicity: the rank of a child is always rank + 1 (it is the number of stones, and check 3 ties the
 *      rank written in the certificate to it).
 *
 * Build: gcc -O2 -std=c99 -o verify_strong4 verify_strong4.c
 * Usage: verify_strong4 [certificate.txt]
 * (With VERIFY_NO_MAIN defined the file compiles without main; the self-check selftest_t6.c uses only its functions.)
 */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if INT_MAX < 2147483647
#error "verify_strong4.c requires at least 32-bit int"
#endif

#define NCODE 43046721                 /* 3^16 */
#define MAX_LINES 10000000L            /* physical line cap to keep line and error counters bounded */
#define BLACK 0
#define WHITE 1

static unsigned char POP[65536];       /* number of elements of a 16-bit mask */
static int T3[65536];                  /* sum 3^p over p in mask */
static unsigned short IMG[8][65536];   /* image of a mask under the D8 symmetry g */
static int T1[256];                    /* ternary weight sum of a mask of active points (<= 8) */

static int lowidx(unsigned m) { int i = 0; while (!(m & 1u)) { m >>= 1; i++; } return i; }

/* ---------------- rules (no capture, no suicide, no pass) ---------------- */
/* point p = (row-1)*4 + (column index).  Neighbours: up/down (+-4), left/right (+-1, not across a row end) */
static unsigned nbr(unsigned m) {
    return ((m << 4) | (m >> 4) | ((m & 0x7777u) << 1) | ((m & 0xEEEEu) >> 1)) & 0xFFFFu;
}
static unsigned group_of(unsigned seed, unsigned stones) {      /* the group containing seed */
    unsigned g = seed, ng;
    for (;;) { ng = (g | nbr(g)) & stones; if (ng == g) return g; g = ng; }
}
static int valid_pos(unsigned bm, unsigned wm) {                /* valid: every group has a liberty */
    unsigned empty = 0xFFFFu & ~(bm | wm);
    int c;
    for (c = 0; c < 2; c++) {
        unsigned st = c ? wm : bm, rest = st;
        while (rest) {
            unsigned g = group_of(rest & (0u - rest), st);
            if (!(nbr(g) & empty)) return 0;
            rest &= ~g;
        }
    }
    return 1;
}
static unsigned legal_mask(unsigned bm, unsigned wm, int colour) {   /* legal <=> the position after the move is valid */
    unsigned e = 0xFFFFu & ~(bm | wm), out = 0, t;
    for (t = e; t; t &= t - 1) {
        unsigned b = t & (0u - t);
        if (colour == BLACK ? valid_pos(bm | b, wm) : valid_pos(bm, wm | b)) out |= b;
    }
    return out;
}

/* ---------------- D8 representative ---------------- */
static int canon(unsigned bm, unsigned wm, unsigned *cb, unsigned *cw) {   /* the image with the smallest ternary code */
    int best = -1, g;
    *cb = bm; *cw = wm;      /* always overwritten at g = 0; set here so that no compiler sees them uninitialised */
    for (g = 0; g < 8; g++) {
        unsigned b = IMG[g][bm], w = IMG[g][wm];
        int code = T3[b] + 2 * T3[w];
        if (best < 0 || code < best) { best = code; *cb = b; *cw = w; }
    }
    return best;
}

static void init_tables(void) {
    int perm[8][16], g, p, m;
    for (g = 0; g < 8; g++)
        for (p = 0; p < 16; p++) {
            int r = p / 4, c = p % 4, t;
            if (g & 4) { t = r; r = c; c = t; }
            if (g & 1) r = 3 - r;
            if (g & 2) c = 3 - c;
            perm[g][p] = r * 4 + c;
        }
    POP[0] = 0; T3[0] = 0;
    for (g = 0; g < 8; g++) IMG[g][0] = 0;
    for (m = 1; m < 65536; m++) {
        int lo = lowidx((unsigned)m), rest = m & (m - 1), pw = 1, i;
        for (i = 0; i < lo; i++) pw *= 3;
        POP[m] = (unsigned char)(POP[rest] + 1);
        T3[m] = T3[rest] + pw;
        for (g = 0; g < 8; g++) IMG[g][m] = (unsigned short)(IMG[g][rest] | (1u << perm[g][lo]));
    }
    for (m = 0; m < 256; m++) T1[m] = T3[m];
}

/* ---------------- R+ datum and signature Sigma8+ (T2 section 2, T3 preamble, T6 section 2) ---------------- */
typedef struct {
    int n, mover;
    unsigned S[2][8];          /* support graph S_c (active points 0..n-1) */
    unsigned B[2][32]; int nb[2];   /* family of false records of size <= 4 */
    unsigned T[2];             /* safe points */
} Sig;

/* Returns the number of active points |A|.  Fills the signature if |A| <= 8. */
static int make_sig(unsigned bm, unsigned wm, int mover, Sig *s) {
    unsigned e = 0xFFFFu & ~(bm | wm);
    unsigned A = legal_mask(bm, wm, BLACK) | legal_mask(bm, wm, WHITE);   /* active points */
    unsigned Z = e & ~A, t;                                               /* frozen points Fr(P) */
    int idx[16], pts[16], n = 0, c, i, j;
    for (t = A; t; t &= t - 1) { int p = lowidx(t); idx[p] = n; pts[n++] = p; }
    if (n > 8) return n;
    s->n = n; s->mover = mover;
#define LOC(dst, mask) do { unsigned _m = (mask), _r = 0; for (; _m; _m &= _m - 1) _r |= 1u << idx[lowidx(_m)]; (dst) = _r; } while (0)
    {
        unsigned gamma[8], touch = 0;
        for (i = 0; i < n; i++) {
            LOC(gamma[i], nbr(1u << pts[i]) & A);                          /* Γ = G[A] */
            if (nbr(1u << pts[i]) & Z) touch |= 1u << i;                   /* active points adjacent to a frozen point */
        }
        for (c = 0; c < 2; c++) {
            unsigned st = c ? wm : bm, rest = st;
            for (i = 0; i < n; i++) s->S[c][i] = gamma[i];
            s->T[c] = touch; s->nb[c] = 0;
            while (rest) {
                unsigned g = group_of(rest & (0u - rest), st), lib = nbr(g) & e, rec;
                rest &= ~g;
                if (lib & Z) { LOC(rec, lib & A); s->T[c] |= rec; }        /* true group: the active points among its liberties are safe points */
                else {                                                     /* false group: its liberty set is a false record */
                    unsigned x;
                    LOC(rec, lib);
                    for (x = rec; x; x &= x - 1) s->S[c][lowidx(x)] |= rec & ~(x & (0u - x));   /* support edges: from every record */
                    if (POP[rec] <= 4) {                                   /* as sets, only records of size <= 4 */
                        int dup = 0;
                        for (j = 0; j < s->nb[c]; j++) if (s->B[c][j] == rec) dup = 1;
                        if (!dup) {
                            /* Bounds check for the fixed-size array B[c][32].  It cannot fail: one colour has at
                             * most 8 groups on the 4x4 board.  If it ever did, stop rather than drop a record. */
                            if (s->nb[c] < 32) s->B[c][s->nb[c]++] = rec;
                            else { fprintf(stderr, "internal error: more than 32 false records\n"); exit(2); }
                        }
                    }
                }
            }
        }
    }
#undef LOC
    return n;
}

/* ---------------- T6: bottom-up set computation that reads only Sigma8+ ---------------- */
static const Sig *G; static unsigned FULL;
static long t6_internal_errors = 0;    /* violated premise of T6.1(a), or closed form / shadow form mismatch (must not occur) */

static int hit(int c, unsigned W) {                    /* hit_c(W): every false record of colour c meets W */
    int j;
    if (POP[FULL & ~W] > 4) t6_internal_errors++;      /* T6.1(a): B_c decides this only when the complement has at most 4 points */
    for (j = 0; j < G->nb[c]; j++) if (!(G->B[c][j] & W)) return 0;
    return 1;
}
/* Takes out one component of S_c[C]: removes it from *rest and returns the component and its S_c-neighbours outside it. */
static unsigned next_comp(int c, unsigned C, unsigned *rest, unsigned *nb) {
    unsigned g = *rest & (0u - *rest), ng, n2, t;
    for (;;) {
        n2 = 0;
        for (t = g; t; t &= t - 1) n2 |= G->S[c][lowidx(t)];
        ng = g | (n2 & C);
        if (ng == g) break;
        g = ng;
    }
    *rest &= ~g; *nb = n2 & ~g;
    return g;
}
static int all_comps_meet(int c, unsigned C, unsigned target) {
    unsigned rest = C, nb;
    while (rest) if (!(next_comp(c, C, &rest, &nb) & target)) return 0;
    return 1;
}
static int phi(int c, unsigned C) { return all_comps_meet(c, C, G->T[c]) && hit(c, C); }             /* φ_c(C) */
static int anc(int c, unsigned C, int t) { return all_comps_meet(c, C | (1u << t), G->T[c] | (1u << t)); }  /* anc_c(C,t) */
static int theorem_v(unsigned CB, unsigned CW) {       /* Theorem V: (V1) and (V2), both colours */
    unsigned U = FULL & ~(CB | CW);
    int c;
    for (c = 0; c < 2; c++) {
        unsigned C = c ? CW : CB, rest = C, nb, g;
        if (!hit(c, C | U)) return 0;                                      /* (V1) */
        while (rest) { g = next_comp(c, C, &rest, &nb); if (!(g & G->T[c]) && !(nb & U)) return 0; }   /* (V2) */
    }
    return 1;
}
static unsigned link_of(int x, unsigned C) {           /* refuge link H_x(C) (T4 section 3).  C is a set of the opponent y */
    int y = 1 - x, t;
    unsigned out = 0;
    for (t = 0; t < G->n; t++) {
        unsigned R;
        if (C >> t & 1u) continue;
        R = FULL & ~(C | (1u << t));
        if (hit(y, C | (1u << t)) && anc(y, C, t) && hit(x, FULL & ~C) && anc(x, R, t)
            && !(phi(x, R) && phi(y, C | (1u << t))))
            out |= 1u << t;
    }
    return out;
}

static unsigned char inV[9][6561], inL[9][6561];       /* V_k, L_k of level k (indexed by the ternary code of the pattern (M,O)) */

/* T6, statement (4): the root pattern (empty, empty) is in L_n  <=>  the mover loses.  1 = mover loses, 0 = mover wins */
static int t6_mover_loses(const Sig *s) {
    int n = s->n, X = s->mover, k;
    unsigned M, O;
    G = s; FULL = (1u << n) - 1u;
    for (k = 0; k <= n; k++) {
        int d = n - k, a = d / 2, b = d - a;           /* |M| = floor(d/2), |O| = ceil(d/2) */
        int m = (d % 2 == 0) ? X : 1 - X;              /* the mover of level k */
        memset(inV[k], 0, 6561); memset(inL[k], 0, 6561);
        for (M = 0; M <= FULL; M++) {
            if (POP[M] != a) continue;
            for (O = 0; O <= FULL; O++) {
                unsigned U, t;
                int code, closed, shadow;
                if ((O & M) || POP[O] != b) continue;
                if (!(m == BLACK ? theorem_v(M, O) : theorem_v(O, M))) continue;
                code = T1[M] + 2 * T1[O];
                inV[k][code] = 1;
                U = FULL & ~(M | O);
                shadow = 1;                            /* shadow form: (M,O) in V_k \ shadow(L_{k-1}) */
                if (k >= 1)
                    for (t = U; t; t &= t - 1)
                        if (inL[k - 1][T1[O] + 2 * T1[M | (t & (0u - t))]]) { shadow = 0; break; }
                if (k == 0) closed = 1;                                                 /* L_0 = V_0 */
                else if (k == 1) {
                    unsigned tt = U;                                                    /* U = {t} */
                    closed = !(phi(m, M | tt) && phi(1 - m, O));
                } else if (k == 2) closed = (link_of(m, O) & ~M) == 0;                  /* H_m(O) ⊆ M */
                else if (k == 3) {
                    closed = 1;
                    for (t = U; t; t &= t - 1) {
                        unsigned v = t & (0u - t);
                        if (inV[2][T1[O] + 2 * T1[M | v]] && (link_of(1 - m, M | v) & ~O) == 0) { closed = 0; break; }
                    }
                } else closed = shadow;                                                 /* L_k = V_k \ ∂L_{k-1}, k = 4..8 */
                if (k >= 1 && k <= 3 && closed != shadow) t6_internal_errors++;         /* T6 §4: W_k = ∂L_{k-1} */
                inL[k][code] = (unsigned char)closed;
            }
        }
    }
    return inL[n][0];
}

#ifndef VERIFY_NO_MAIN
/* ---------------- certificate ---------------- */
static unsigned char *cert;            /* 0 absent, 1 L, 2 + v : W v      (indexed by the ternary code of the D8 representative) */
static unsigned char *flag;            /* bit 0: reached in the forward enumeration, bit 1: T6 computed, bit 2: T6 result = mover loses */
typedef struct { unsigned short bm, wm; long line; } Node;
static Node *nodes; static long nnodes = 0;
static long errors = 0;
static void err(const char *msg, long line, unsigned bm, unsigned wm) {
    errors++;
    if (errors <= 25) {
        int r, c;
        printf("ERROR: %s", msg);
        if (line > 0) printf(" (line %ld)", line);
        printf("  board ");
        for (r = 3; r >= 0; r--) {
            for (c = 0; c < 4; c++) { unsigned b = 1u << (r * 4 + c); putchar(bm & b ? 'B' : wm & b ? 'W' : '.'); }
            if (r) putchar('/');
        }
        putchar('\n');
    }
}

static long st_edges_node = 0, st_edges_t6 = 0, st_t6_evals = 0;
/* Does the mover lose in the child (cb, cw; mover cm)?  1 loses, 0 wins, -1 undecidable (error) */
static int child_loses(unsigned cb, unsigned cw, int cm) {
    unsigned b, w;
    int code = canon(cb, cw, &b, &w);
    static Sig s;
    if (cert[code]) { st_edges_node++; return cert[code] == 1; }           /* node of the certificate: the written value */
    if (!(flag[code] & 2)) {
        int n = make_sig(b, w, cm, &s);
        if (n > 8) return -1;                                              /* |A| >= 9 but not in the certificate */
        flag[code] |= 2; st_t6_evals++;
        if (t6_mover_loses(&s)) flag[code] |= 4;
    }
    st_edges_t6++;
    return (flag[code] & 4) != 0;
}

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "certificate.txt";
    FILE *f;
    char line[256];
    long ln = 0, i;
    clock_t t0 = clock();
    long by_rank[8][2];
    long reached[8], reached_resid[8], missing = 0, unreachable = 0;
    Node *front, *next; long nf, nn;
    int r;

    init_tables();
    cert = (unsigned char *)calloc(NCODE, 1); flag = (unsigned char *)calloc(NCODE, 1);
    nodes = (Node *)malloc(sizeof(Node) * 200000);
    front = (Node *)malloc(sizeof(Node) * 200000); next = (Node *)malloc(sizeof(Node) * 200000);
    if (!cert || !flag || !nodes || !front || !next) { printf("out of memory\n"); return 2; }
    memset(by_rank, 0, sizeof by_rank);

    /* ---- checks 1, 3: reading and consistency of the positions ---- */
    f = fopen(path, "rb");
    if (!f) { printf("cannot open %s\n", path); return 2; }
    for (;;) {
        size_t len = 0;
        int ch, has_nul = 0, overflow = 0;
        unsigned bm = 0, wm = 0, cb, cw;
        int rank, k, bad = 0, mv = -1, isW = 0, code;
        while ((ch = fgetc(f)) != EOF && ch != '\n') {
            if (ch == '\0') has_nul = 1;
            if (len < sizeof(line) - 1) line[len++] = (char)ch;
            else overflow = 1;
        }
        if (ferror(f)) { printf("ERROR: read error on %s\n", path); fclose(f); return 2; }
        if (ch == EOF && len == 0 && !overflow && !has_nul) break;
        if (ln >= MAX_LINES) { printf("ERROR: too many lines (> %ld)\n", (long)MAX_LINES); fclose(f); return 2; }
        ln++;
        if (has_nul) { errors++; if (errors <= 25) printf("ERROR: embedded NUL byte on line %ld\n", ln); continue; }
        if (!overflow && len > 0 && line[len - 1] == '\r') len--;
        line[len] = '\0';
        if (len == 0) continue;
        if (line[0] == '#') continue;        /* whole physical comment line already consumed up to '\n' or EOF */
        if (overflow) { errors++; if (errors <= 25) printf("ERROR: overlong line %ld\n", ln); continue; }
        /* format:  d SP bbbb/bbbb/bbbb/bbbb SP - > SP (L | W SP xy)      length 26 or 29 */
        if (!(len == 26 || len == 29) || line[0] < '0' || line[0] > '7' || line[1] != ' ' || line[21] != ' '
            || line[22] != '-' || line[23] != '>' || line[24] != ' ') bad = 1;
        for (k = 0; k < 19 && !bad; k++) {
            char bch = line[2 + k];
            if (k % 5 == 4) { if (bch != '/') bad = 1; }
            else {
                int row = 3 - k / 5, col = k % 5;
                if (bch == 'B') bm |= 1u << (row * 4 + col);
                else if (bch == 'W') wm |= 1u << (row * 4 + col);
                else if (bch != '.') bad = 1;
            }
        }
        if (!bad) {
            if (len == 26) { if (line[25] != 'L') bad = 1; isW = 0; }
            else {
                isW = 1;
                if (line[25] != 'W' || line[26] != ' ' || line[27] < 'a' || line[27] > 'd' || line[28] < '1' || line[28] > '4') bad = 1;
                else mv = (line[27] - 'a') + 4 * (line[28] - '1');
            }
        }
        if (bad) { errors++; if (errors <= 25) printf("ERROR: malformed line %ld: %s\n", ln, line); continue; }
        rank = line[0] - '0';
        if (POP[bm | wm] != rank) { err("stone count differs from rank", ln, bm, wm); continue; }
        if (POP[bm] - POP[wm] != rank % 2) { err("stone balance does not match the side to move", ln, bm, wm); continue; }
        if (!valid_pos(bm, wm)) { err("invalid position (a group without liberty)", ln, bm, wm); continue; }
        code = canon(bm, wm, &cb, &cw);
        if (cb != bm || cw != wm) { err("not the D8 representative", ln, bm, wm); continue; }
        if (POP[legal_mask(bm, wm, BLACK) | legal_mask(bm, wm, WHITE)] < 9) { err("|A| <= 8 (T6 domain, must not be in the certificate)", ln, bm, wm); continue; }
        if (cert[code]) { err("duplicate position", ln, bm, wm); continue; }
        cert[code] = (unsigned char)(isW ? 2 + mv : 1);
        if (nnodes >= 200000) { printf("too many nodes\n"); fclose(f); return 2; }
        nodes[nnodes].bm = (unsigned short)bm; nodes[nnodes].wm = (unsigned short)wm; nodes[nnodes].line = ln; nnodes++;
        by_rank[rank][isW]++;
    }
    fclose(f);

    /* ---- check 2: completeness (forward enumeration of the D8 representatives reachable from the empty board by legal moves up to rank 7) ---- */
    nf = 1; front[0].bm = 0; front[0].wm = 0; front[0].line = 0; flag[0] |= 1;
    for (r = 0; r <= 7; r++) {
        nn = 0; reached[r] = nf; reached_resid[r] = 0;
        for (i = 0; i < nf; i++) {
            unsigned bm = front[i].bm, wm = front[i].wm, mv, t;
            unsigned lb = legal_mask(bm, wm, BLACK), lw = legal_mask(bm, wm, WHITE);
            if (POP[lb | lw] >= 9) {
                reached_resid[r]++;
                if (!cert[T3[bm] + 2 * T3[wm]]) { missing++; err("reachable position with |A| >= 9 is missing from the certificate", 0, bm, wm); }
            }
            if (r == 7) continue;
            mv = (r % 2 == 0) ? lb : lw;
            for (t = mv; t; t &= t - 1) {
                unsigned b = t & (0u - t), cb, cw;
                int code = (r % 2 == 0) ? canon(bm | b, wm, &cb, &cw) : canon(bm, wm | b, &cb, &cw);
                if (!(flag[code] & 1)) {
                    flag[code] |= 1;
                    if (nn >= 200000) { printf("frontier overflow\n"); return 2; }
                    next[nn].bm = (unsigned short)cb; next[nn].wm = (unsigned short)cw; next[nn].line = 0; nn++;
                }
            }
        }
        { Node *tmp = front; front = next; next = tmp; nf = nn; }
    }
    for (i = 0; i < nnodes; i++)
        if (!(flag[T3[nodes[i].bm] + 2 * T3[nodes[i].wm]] & 1)) {
            unreachable++; err("certificate position is not reachable from the empty board", nodes[i].line, nodes[i].bm, nodes[i].wm);
        }

    /* ---- checks 4, 5: certification of the values ---- */
    for (i = 0; i < nnodes; i++) {
        unsigned bm = nodes[i].bm, wm = nodes[i].wm, t;
        int rank = POP[bm | wm], m = rank % 2;                 /* mover: even rank = Black */
        int c = cert[T3[bm] + 2 * T3[wm]], res;
        unsigned legal = legal_mask(bm, wm, m);
        if (c >= 2) {                                           /* W v */
            unsigned b = 1u << (c - 2);
            if (!(legal & b)) { err("W move is not legal", nodes[i].line, bm, wm); continue; }
            res = (m == BLACK) ? child_loses(bm | b, wm, 1 - m) : child_loses(bm, wm | b, 1 - m);
            if (res < 0) err("child of W move has |A| >= 9 but is not in the certificate", nodes[i].line, bm, wm);
            else if (res != 1) err("W move does not lead to a lost position for the opponent", nodes[i].line, bm, wm);
        } else {                                                /* L */
            for (t = legal; t; t &= t - 1) {
                unsigned b = t & (0u - t);
                res = (m == BLACK) ? child_loses(bm | b, wm, 1 - m) : child_loses(bm, wm | b, 1 - m);
                if (res < 0) { err("child of L node has |A| >= 9 but is not in the certificate", nodes[i].line, bm, wm); break; }
                if (res != 0) { err("L node has a legal move to a position lost for the opponent", nodes[i].line, bm, wm); break; }
            }
        }
    }
    if (t6_internal_errors) { errors += t6_internal_errors; printf("ERROR: T6 internal consistency failures: %ld\n", t6_internal_errors); }

    printf("certificate: %s\n", path);
    printf("  nodes                         %ld\n", nnodes);
    for (r = 0; r <= 7; r++)
        printf("  rank %d   nodes W %6ld  L %6ld | reachable D8 classes %6ld  with |A|>=9 %6ld  with |A|<=8 %6ld\n",
               r, by_rank[r][1], by_rank[r][0], reached[r], reached_resid[r], reached[r] - reached_resid[r]);
    {
        long tr = 0, trr = 0, w = 0, l = 0;
        for (r = 0; r <= 7; r++) { tr += reached[r]; trr += reached_resid[r]; w += by_rank[r][1]; l += by_rank[r][0]; }
        printf("  total    nodes W %6ld  L %6ld | reachable D8 classes %6ld  with |A|>=9 %6ld  with |A|<=8 %6ld\n", w, l, tr, trr, tr - trr);
    }
    printf("  missing from certificate      %ld\n", missing);
    printf("  certificate nodes unreachable %ld\n", unreachable);
    printf("  child edges to certificate    %ld\n", st_edges_node);
    printf("  child edges to T6 terminals   %ld\n", st_edges_t6);
    printf("  distinct T6 terminals (D8)    %ld\n", st_t6_evals);
    printf("  seconds                       %.1f\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    printf("  errors                        %ld\n", errors);
    printf("RESULT: %s\n", errors ? "FAIL" : "PASS (0 errors)");
    return errors ? 1 : 0;
}
#endif
