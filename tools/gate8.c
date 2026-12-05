/* gate8.c — NoGo8+ gate diagnostic on arbitrary finite simple graphs (oracle diagnostic measurement, not a proof).
 *
 * Input lines (stdin):
 *   G <bm> <wm> <expect> <weight> <rank>          4x4 grid position (expect 1 WIN / 2 LOSE for mover, from oracle4)
 *   E <NV> <mover> <colstr> <m> u1 v1 ... um vm    general graph (colstr over '.BW'); expect computed by brute force
 * For every instance with |A| <= NMAX:
 *   1. physical position -> R+ datum (A, support graphs S_c, false records, safe sets T_c)
 *   2. abstract placement game on the datum (static validity with T) -> value, optimal length (DTW), layer profile
 *   3. ground truth: oracle value (G) or physical brute force (E); report mismatch
 *   4. terminal lemma TL (|U| = 2 and |U| = 1, closed form) vs the abstract solver; variants T-blind and blocker<=3
 *   5. realisation lemma: rebuild a gadget graph with <= 1 frozen point from the datum, brute-force it physically
 * Per-instance output line (stdout):
 *   kind n beta Tnz maxfal nfal4 weight rank vabs truth dtw real tlstates tlmis tlmis_tb tlmis_b3 last_legal
 *   ts2_states ts2_mis ts3_states ts3_mis ts3_mis_tb ts3_mis_b3 ts3_degree_decided
 *   then layer profile: for d=0..n  "stuck kill deep" (counts of distinct reachable placements)
 * Build: gcc -O2 -o gate8.exe gate8.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
#define MAXV 32
#define NMAX 9
#define MAXF 64

static int NV; static u32 adj[MAXV]; static u32 VMASK;
static inline int popc(u32 x) { return __builtin_popcount(x); }
static inline int ctz(u32 x) { return __builtin_ctz(x); }

/* ---------- physical layer ---------- */
static int phys_valid(u32 bm, u32 wm) {
    u32 em = VMASK & ~(bm | wm);
    for (int c = 0; c < 2; c++) {
        u32 S = c ? wm : bm, rest = S;
        while (rest) {
            u32 g = 1u << ctz(rest), fr = g;
            while (fr) { int v = ctz(fr); fr &= fr - 1; u32 nb = adj[v] & S & ~g; g |= nb; fr |= nb; }
            rest &= ~g;
            u32 lib = 0, t = g;
            while (t) { int v = ctz(t); t &= t - 1; lib |= adj[v]; }
            if (!(lib & em)) return 0;
        }
    }
    return 1;
}
static int8_t *pm; static int pk; static int pE[16]; static long p3[20];
static int psolve(u32 bm, u32 wm, long code, int mover) {
    if (pm[code]) return pm[code];
    int res = 2;
    for (int i = 0; i < pk; i++) {
        int v = pE[i];
        if (((bm | wm) >> v) & 1) continue;
        u32 nb = bm, nw = wm;
        if (mover == 0) nb |= 1u << v; else nw |= 1u << v;
        if (!phys_valid(nb, nw)) continue;
        if (psolve(nb, nw, code + (mover + 1) * p3[i], 1 - mover) == 2) { res = 1; break; }
    }
    pm[code] = (int8_t)res;
    return res;
}
static int phys_value(u32 bm, u32 wm, int mover) {
    u32 em = VMASK & ~(bm | wm);
    pk = 0;
    for (u32 t = em; t; t &= t - 1) pE[pk++] = ctz(t);
    if (pk > 13) return -1;
    long sz = p3[pk];
    pm = calloc(sz, 1);
    int r = psolve(bm, wm, 0, mover);
    free(pm);
    return r;
}

/* ---------- datum ---------- */
static int n; static u32 FULL; static u32 S[2][NMAX], T[2], fal[2][MAXF]; static int nf[2];
static u32 EA[NMAX]; static int pts[NMAX]; static int beta_;
static int build_datum(u32 bm, u32 wm) {
    u32 em = VMASK & ~(bm | wm), LB = 0, LW = 0;
    for (u32 t = em; t; t &= t - 1) {
        int v = ctz(t);
        if (phys_valid(bm | 1u << v, wm)) LB |= 1u << v;
        if (phys_valid(bm, wm | 1u << v)) LW |= 1u << v;
    }
    u32 A = LB | LW, Z = em & ~A;
    n = popc(A); beta_ = popc(Z);
    if (n > NMAX) return 0;
    int id[MAXV]; int k = 0;
    for (u32 t = A; t; t &= t - 1) { int v = ctz(t); id[v] = k; pts[k++] = v; }
    FULL = n == 32 ? 0xffffffffu : ((1u << n) - 1);
#define MAP(m) ({ u32 _r = 0, _t = (m); while (_t) { int _v = ctz(_t); _t &= _t - 1; _r |= 1u << id[_v]; } _r; })
    u32 tag = 0;
    for (int i = 0; i < n; i++) { EA[i] = MAP(adj[pts[i]] & A); if (adj[pts[i]] & Z) tag |= 1u << i; }
    for (int c = 0; c < 2; c++) {
        T[c] = tag; nf[c] = 0;
        u32 Sm = c ? wm : bm, rest = Sm;
        while (rest) {
            u32 g = 1u << ctz(rest), fr = g;
            while (fr) { int v = ctz(fr); fr &= fr - 1; u32 nb = adj[v] & Sm & ~g; g |= nb; fr |= nb; }
            rest &= ~g;
            u32 lib = 0, t = g;
            while (t) { int v = ctz(t); t &= t - 1; lib |= adj[v]; }
            lib &= em;
            if (lib & Z) T[c] |= MAP(lib & A);
            else {
                u32 R = MAP(lib); int dup = 0;
                for (int j = 0; j < nf[c]; j++) if (fal[c][j] == R) dup = 1;
                if (!dup && nf[c] < MAXF) fal[c][nf[c]++] = R;
            }
        }
        for (int i = 0; i < n; i++) S[c][i] = EA[i];
        for (int j = 0; j < nf[c]; j++)
            for (u32 a = fal[c][j]; a; a &= a - 1) { int x = ctz(a); S[c][x] |= fal[c][j] & ~(1u << x); }
    }
    return 1;
}

/* ---------- abstract static validity (with T) ---------- */
static u32 comp_of(int c, u32 C, int s, u32 *nbr) {
    u32 g = 1u << s, fr = g, nb = 0;
    while (fr) { int v = ctz(fr); fr &= fr - 1; nb |= S[c][v]; u32 x = S[c][v] & C & ~g; g |= x; fr |= x; }
    *nbr = nb; return g;
}
static int avalid(u32 CB, u32 CW) {
    u32 U = FULL & ~(CB | CW);
    for (int c = 0; c < 2; c++) {
        u32 C = c ? CW : CB;
        for (int j = 0; j < nf[c]; j++) if (!(fal[c][j] & (C | U))) return 0;
        u32 rest = C;
        while (rest) {
            u32 nb, g = comp_of(c, C, ctz(rest), &nb);
            rest &= ~g;
            if (!(g & T[c]) && !(nb & U)) return 0;
        }
    }
    return 1;
}

/* ---------- closed-form terminal lemma pieces (separate code path) ---------- */
static int hit(int c, u32 C, int b3) {            /* every false c-record (size<=3 if b3) meets C */
    for (int j = 0; j < nf[c]; j++) { if (b3 && popc(fal[c][j]) > 3) continue; if (!(fal[c][j] & C)) return 0; }
    return 1;
}
static int anchor_ref(int c, u32 C, int t, int tb) { /* every component of S_c[C + t] meets T_c or contains t */
    u32 V = C | 1u << t, rest = V, Tc = tb ? 0 : T[c];
    while (rest) {
        u32 nb, g = comp_of(c, V, ctz(rest), &nb);
        rest &= ~g;
        if (!(g & (Tc | 1u << t))) return 0;
    }
    return 1;
}
static int phi(int c, u32 C, int tb, int b3) {     /* fully self-sufficient set: no refuge at all */
    u32 rest = C, Tc = tb ? 0 : T[c];
    while (rest) {
        u32 nb, g = comp_of(c, C, ctz(rest), &nb);
        rest &= ~g;
        if (!(g & Tc)) return 0;
    }
    return hit(c, C, b3);
}
/* TL prediction: 1 WIN / 2 LOSE for mover x at a placement with |U| in {1,2} */
static int tl_predict(int x, u32 CX, u32 CY, u32 U, int tb, int b3) {
    int y = 1 - x;
    if (popc(U) == 1) {
        int t = ctz(U);
        return (phi(x, CX | 1u << t, tb, b3) && phi(y, CY, tb, b3)) ? 1 : 2;
    }
    int a = ctz(U), b = ctz(U & (U - 1));
    for (int r = 0; r < 2; r++) {
        int u = r ? b : a, t = r ? a : b;
        u32 X2 = CX | 1u << u;
        int legal = hit(x, X2 | 1u << t, b3) && anchor_ref(x, X2, t, tb) && hit(y, CY | 1u << t, b3) && anchor_ref(y, CY, t, tb);
        if (legal && !(phi(x, X2, tb, b3) && phi(y, CY | 1u << t, tb, b3))) return 1;
    }
    return 2;
}

/* ---------- triple-shadow / cover form (TS) ----------
 * For the second player's set C (all of A except the last two vacancies is occupied after X's last move),
 * the final position (X on A\(C+t), Y on C, refuge t) depends only on (C, t).  Define the X-refuge link
 *   H_X(C) = { t in A\C : t in rho_Y(C), delta_X(C,t), and NOT [phi_X(A\C\t) and phi_Y(C+t)] }.
 * Shadow form (|U| = 2, X to move):  X wins  <=>  H_X(C) not contained in C_X.
 * Cover form  (|U| = 3, Y to move):  Y wins  <=>  some legal k has H_X(C_Y + k) contained in C_X.         */
static u32 HX(int x, u32 C, int tb, int b3) {
    int y = 1 - x; u32 H = 0;
    for (u32 r = FULL & ~C; r; r &= r - 1) {
        int t = ctz(r); u32 XS = FULL & ~C & ~(1u << t);
        if (!(anchor_ref(y, C, t, tb) && hit(y, C | 1u << t, b3))) continue;      /* t in rho_Y(C) */
        if (!(anchor_ref(x, XS, t, tb) && hit(x, XS | 1u << t, b3))) continue;    /* delta_X(C,t) */
        if (phi(x, XS, tb, b3) && phi(y, C | 1u << t, tb, b3)) continue;          /* Y would have the last move */
        H |= 1u << t;
    }
    return H;
}
static long ts2_states, ts2_mis, ts3_states, ts3_mis, ts3_mis_tb, ts3_mis_b3, ts3_degdec;
static int ts3_predict(int y, u32 CY, u32 CX, u32 U, int tb, int b3, int *degdec) {
    int x = 1 - y, win = 0, alldeg = 1;
    for (u32 r = U; r; r &= r - 1) {
        int k = ctz(r);
        u32 nB = y == 0 ? CY | 1u << k : CX, nW = y == 0 ? CX : CY | 1u << k;
        if (!avalid(nB, nW)) continue;
        u32 H = HX(x, CY | 1u << k, tb, b3);
        if (!(popc(H) == 0 || popc(H) > popc(CX))) alldeg = 0;   /* degree alone does not decide */
        if ((H & ~CX) == 0) win = 1;
    }
    if (degdec) *degdec = alldeg;
    return win ? 1 : 2;
}

/* ---------- abstract solver ---------- */
static int8_t *av; static int8_t *adt; static int8_t *ast; static int p3n[NMAX + 1];
static int m0;
static long Lst[NMAX + 1], Lki[NMAX + 1], Lde[NMAX + 1];
static long tl_states, tl_mis, tl_mis_tb, tl_mis_b3, last_legal;
static int asolve(u32 CB, u32 CW, int code) {
    if (av[code]) return av[code];
    int d = popc(CB | CW), mover = (d % 2 == 0) ? m0 : 1 - m0;
    u32 U = FULL & ~(CB | CW);
    int anyL = 0, win = 0, kill = 0, bestw = 99, worstl = -1;
    for (u32 t = U; t; t &= t - 1) {
        int u = ctz(t);
        u32 nB = CB, nW = CW;
        if (mover == 0) nB |= 1u << u; else nW |= 1u << u;
        if (!avalid(nB, nW)) continue;
        anyL = 1;
        int cc = code + (mover + 1) * p3n[u];
        int r = asolve(nB, nW, cc);
        if (r == 2) { win = 1; if (adt[cc] + 1 < bestw) bestw = adt[cc] + 1; if (ast[cc]) kill = 1; }
        else if (adt[cc] + 1 > worstl) worstl = adt[cc] + 1;
    }
    int res = win ? 1 : 2;
    av[code] = (int8_t)res; adt[code] = (int8_t)(win ? bestw : anyL ? worstl : 0); ast[code] = !anyL;
    if (!anyL) Lst[d]++; else if (kill) Lki[d]++; else Lde[d]++;
    int ru = popc(U);
    if (ru == 1 || ru == 2) {
        u32 CX = mover == 0 ? CB : CW, CY = mover == 0 ? CW : CB;
        tl_states++;
        if (tl_predict(mover, CX, CY, U, 0, 0) != res) tl_mis++;
        if (tl_predict(mover, CX, CY, U, 1, 0) != res) tl_mis_tb++;
        if (tl_predict(mover, CX, CY, U, 0, 1) != res) tl_mis_b3++;
        if (ru == 1 && anyL) last_legal++;
        if (ru == 2) { ts2_states++; if ((((HX(mover, CY, 0, 0) & ~CX) ? 1 : 2) != res)) ts2_mis++; }
    }
    if (ru == 3) {
        u32 CY = mover == 0 ? CB : CW, CX = mover == 0 ? CW : CB; int dd;
        ts3_states++;
        if (ts3_predict(mover, CY, CX, U, 0, 0, &dd) != res) ts3_mis++;
        if (dd) ts3_degdec++;
        if (ts3_predict(mover, CY, CX, U, 1, 0, NULL) != res) ts3_mis_tb++;
        if (ts3_predict(mover, CY, CX, U, 0, 1, NULL) != res) ts3_mis_b3++;
    }
    return res;
}

/* ---------- realisation lemma: gadget graph with <= 1 frozen point ---------- */
static int realise_and_solve(int mover) {
    /* vertices: 0..n-1 active; then f, b0, w0 (if T nonempty); then one stone per false record; one per T-only point */
    u32 sadj[MAXV]; int nv = n; u32 bm = 0, wm = 0; memset(sadj, 0, sizeof sadj);
    for (int i = 0; i < n; i++) sadj[i] = EA[i];
    int f = -1;
#define EDGE(a, b) do { sadj[a] |= 1u << (b); sadj[b] |= 1u << (a); } while (0)
    if (T[0] | T[1]) {
        if (nv + 3 > MAXV) return -1;
        f = nv++; int b0 = nv++, w0 = nv++;
        bm |= 1u << b0; wm |= 1u << w0; EDGE(f, b0); EDGE(f, w0);
        for (int i = 0; i < n; i++) if ((T[0] & T[1]) >> i & 1) EDGE(i, f);
        for (int c = 0; c < 2; c++)
            for (int i = 0; i < n; i++) if ((T[c] & ~T[1 - c]) >> i & 1) {
                if (nv >= MAXV) return -1;
                int g = nv++; if (c == 0) bm |= 1u << g; else wm |= 1u << g;
                EDGE(g, i); EDGE(g, f);
            }
    }
    for (int c = 0; c < 2; c++)
        for (int j = 0; j < nf[c]; j++) {
            if (nv >= MAXV) return -1;
            int g = nv++; if (c == 0) bm |= 1u << g; else wm |= 1u << g;
            for (u32 a = fal[c][j]; a; a &= a - 1) EDGE(g, ctz(a));
        }
    int saveNV = NV; u32 saveadj[MAXV], saveV = VMASK; memcpy(saveadj, adj, sizeof adj);
    NV = nv; memcpy(adj, sadj, sizeof adj); VMASK = nv == 32 ? 0xffffffffu : ((1u << nv) - 1);
    int r = phys_valid(bm, wm) ? phys_value(bm, wm, mover) : -2;
    if (r > 0) {                       /* check Fr(P*) = {f} (or empty) and A(P*) = the n active vertices */
        u32 em = VMASK & ~(bm | wm), Lg = 0;
        for (u32 t = em; t; t &= t - 1) { int v = ctz(t); if (phys_valid(bm | 1u << v, wm) || phys_valid(bm, wm | 1u << v)) Lg |= 1u << v; }
        u32 want = (n == 32 ? 0xffffffffu : ((1u << n) - 1));
        u32 wantF = f >= 0 ? 1u << f : 0;
        if (Lg != want || (em & ~Lg) != wantF) r = -3;
    }
    NV = saveNV; memcpy(adj, saveadj, sizeof adj); VMASK = saveV;
    return r;
}

int main(int argc, char **argv) {
    int do_real = argc > 1 ? atoi(argv[1]) : 1;
    p3[0] = 1; for (int i = 1; i < 20; i++) p3[i] = p3[i - 1] * 3;
    for (int i = 0; i <= NMAX; i++) p3n[i] = (int)p3[i];
    char kind[4]; static char line[4096];
    av = malloc(p3[NMAX]); adt = malloc(p3[NMAX]); ast = malloc(p3[NMAX]);
    while (fgets(line, sizeof line, stdin)) {
        u32 bm = 0, wm = 0; int expect = -1; long weight = 1; int rank = -1, mover;
        char *p = line; int off;
        if (sscanf(p, "%1s%n", kind, &off) != 1) continue; p += off;
        if (kind[0] == 'G') {
            unsigned b, w; sscanf(p, "%u %u %d %ld %d", &b, &w, &expect, &weight, &rank);
            bm = b; wm = w; NV = 16; VMASK = 0xFFFF;
            for (int v = 0; v < 16; v++) {
                int r = v / 4, c = v % 4; adj[v] = 0;
                if (r > 0) adj[v] |= 1u << (v - 4); if (r < 3) adj[v] |= 1u << (v + 4);
                if (c > 0) adj[v] |= 1u << (v - 1); if (c < 3) adj[v] |= 1u << (v + 1);
            }
            mover = popc(bm) == popc(wm) ? 0 : 1;
        } else {
            char cs[64]; int m;
            sscanf(p, "%d %d %63s %d%n", &NV, &mover, cs, &m, &off); p += off;
            VMASK = NV == 32 ? 0xffffffffu : ((1u << NV) - 1);
            memset(adj, 0, sizeof adj);
            for (int v = 0; v < NV; v++) { if (cs[v] == 'B') bm |= 1u << v; else if (cs[v] == 'W') wm |= 1u << v; }
            for (int e = 0; e < m; e++) { int a, b; sscanf(p, "%d %d%n", &a, &b, &off); p += off; adj[a] |= 1u << b; adj[b] |= 1u << a; }
            if (!phys_valid(bm, wm)) { printf("X invalid\n"); continue; }
            rank = popc(bm | wm);
        }
        if (!build_datum(bm, wm)) continue;
        m0 = mover;
        memset(av, 0, p3[n]); memset(Lst, 0, sizeof Lst); memset(Lki, 0, sizeof Lki); memset(Lde, 0, sizeof Lde);
        tl_states = tl_mis = tl_mis_tb = tl_mis_b3 = last_legal = 0; ts2_states = ts2_mis = ts3_states = ts3_mis = ts3_mis_tb = ts3_mis_b3 = ts3_degdec = 0;
        int vabs = asolve(0, 0, 0);
        int dtw = adt[0];
        int truth = expect;
        if (kind[0] == 'E') truth = phys_value(bm, wm, mover);
        int real = do_real ? realise_and_solve(mover) : 0;
        int maxf = 0, nf4 = 0;
        for (int c = 0; c < 2; c++) for (int j = 0; j < nf[c]; j++) { int s = popc(fal[c][j]); if (s > maxf) maxf = s; if (s >= 4) nf4++; }
        printf("%c %d %d %d %d %d %ld %d %d %d %d %d %ld %ld %ld %ld %ld", kind[0], n, beta_, (T[0] | T[1]) ? 1 : 0, maxf, nf4,
               weight, rank, vabs, truth, dtw, real, tl_states, tl_mis, tl_mis_tb, tl_mis_b3, last_legal);
        printf(" %ld %ld %ld %ld %ld %ld %ld", ts2_states, ts2_mis, ts3_states, ts3_mis, ts3_mis_tb, ts3_mis_b3, ts3_degdec);
        for (int d = 0; d <= n; d++) printf(" %ld %ld %ld", Lst[d], Lki[d], Lde[d]);
        printf("\n");
    }
    return 0;
}
