/* t6check.c — T6 (NoGo8+) closed-form chain vs ground truth (oracle diagnostic measurement, not a proof).
 *
 * The T6 evaluator below is a BOTTOM-UP set-operation chain that reads ONLY the signature Sigma8+
 *   (support graphs S_B, S_W; false records of size <= 4 as blockers; T_B, T_W; root mover)
 * and never calls a game-tree search:
 *   level k = |U| (remaining active points)
 *     V_k  : valid patterns            Theorem V (T3)
 *     L_0  : every valid pattern       (no move)
 *     L_1  : TL-1                      (T4)
 *     L_2  : TS-2  H_x(C_y) inside C_x (T4)
 *     L_3  : TS-3  no legal k with H_x(C_y + k) inside C_x (T4)
 *     L_k  = V_k minus shadow(L_{k-1})   for k = 4..8        (T6)
 *   labels at a valid pattern: move v is legal iff child in V_{k-1}; winning iff child in L_{k-1}.
 * Ground truth is computed by a separate path:
 *   G lines (4x4): oracle4 value table (values_3pow16.bin) — validity = table byte != 0
 *   E lines (general graphs): physical validity + exhaustive physical game search without pruning
 * Compared at EVERY pattern of EVERY level (k = 0..n): validity, value, and every move label;
 * plus frozen points (never legal) and early terminations (valid pattern, k >= 4, no legal move).
 * Mutants (sensitivity): 'b3' = blockers of size <= 3 only; 'nomask' = shadow taken without the validity mask.
 *
 * Usage: t6check.exe values_3pow16.bin [mutants=0|1] < lines      (the table is required for G lines;
 *        pass "-" instead of a table for input with E lines only)
 * Exit status 1 if the table cannot be read or is not exactly 3^16 bytes, if a G line arrives without a
 * table, or if no instance was read.
 * Build: gcc -O2 -o t6check.exe t6check.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32;
#define MAXV 32
#define NMAX 8
static inline int popc(u32 x) { return __builtin_popcount(x); }
static inline int ctz(u32 x) { return __builtin_ctz(x); }

/* ================= ground truth: physical rules ================= */
static int NV; static u32 adj[MAXV], VMASK;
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
static int8_t *pf; static int pk; static int pE[16]; static long p3[20];
static int pfull(u32 bm, u32 wm, long code, int mover) {      /* exhaustive, no pruning */
    if (pf[code]) return pf[code];
    int res = 2;
    for (int i = 0; i < pk; i++) {
        int v = pE[i];
        if (((bm | wm) >> v) & 1) continue;
        u32 nb = bm, nw = wm;
        if (mover == 0) nb |= 1u << v; else nw |= 1u << v;
        if (!phys_valid(nb, nw)) continue;
        if (pfull(nb, nw, code + (mover + 1) * p3[i], 1 - mover) == 2) res = 1;
    }
    pf[code] = (int8_t)res;
    return res;
}

/* ================= signature Sigma8+ ================= */
static int n; static u32 FULL; static u32 Sg[2][NMAX], Tg[2]; static u32 blk[2][256]; static int nblk[2];
static int pts[NMAX]; static u32 Zfr; static int maxrec, nrec4, nrec5;
static int build_signature(u32 bm, u32 wm) {
    u32 em = VMASK & ~(bm | wm), LB = 0, LW = 0;
    for (u32 t = em; t; t &= t - 1) {
        int v = ctz(t);
        if (phys_valid(bm | 1u << v, wm)) LB |= 1u << v;
        if (phys_valid(bm, wm | 1u << v)) LW |= 1u << v;
    }
    u32 A = LB | LW; Zfr = em & ~A;
    n = popc(A);
    if (n > NMAX) return 0;
    int id[MAXV], k = 0;
    for (u32 t = A; t; t &= t - 1) { int v = ctz(t); id[v] = k; pts[k++] = v; }
    FULL = (1u << n) - 1;
    maxrec = nrec4 = nrec5 = 0;
    for (int c = 0; c < 2; c++) {
        Tg[c] = 0; nblk[c] = 0;
        for (int i = 0; i < n; i++) {
            Sg[c][i] = 0;
            for (u32 t = adj[pts[i]] & A; t; t &= t - 1) Sg[c][i] |= 1u << id[ctz(t)];
            if (adj[pts[i]] & Zfr) Tg[c] |= 1u << i;
        }
        u32 Sm = c ? wm : bm, rest = Sm;
        while (rest) {
            u32 g = 1u << ctz(rest), fr = g;
            while (fr) { int v = ctz(fr); fr &= fr - 1; u32 nb = adj[v] & Sm & ~g; g |= nb; fr |= nb; }
            rest &= ~g;
            u32 lib = 0, t = g;
            while (t) { int v = ctz(t); t &= t - 1; lib |= adj[v]; }
            lib &= em;
            u32 R = 0;
            for (u32 a = lib & A; a; a &= a - 1) R |= 1u << id[ctz(a)];
            if (lib & Zfr) { Tg[c] |= R; continue; }
            for (u32 a = R; a; a &= a - 1) Sg[c][ctz(a)] |= R & ~(1u << ctz(a));   /* support edges: every size */
            int s = popc(R);
            if (s > maxrec) maxrec = s;
            if (s == 4) nrec4++;
            if (s >= 5) { nrec5++; continue; }                                    /* blockers: size <= 4 only */
            int dup = 0;
            for (int j = 0; j < nblk[c]; j++) if (blk[c][j] == R) dup = 1;
            if (!dup) blk[c][nblk[c]++] = R;
        }
    }
    return 1;
}

/* ================= T6 evaluator (reads the signature only) ================= */
static int BMAX;                                   /* blocker size cap: 4 (theorem) or 3 (mutant b3) */
static int hitS(int c, u32 W) {                    /* every blocker of colour c meets W */
    for (int j = 0; j < nblk[c]; j++) { if (popc(blk[c][j]) > BMAX) continue; if (!(blk[c][j] & W)) return 0; }
    return 1;
}
static u32 closure(int c, u32 V, u32 seed) {       /* S_c[V]-component containing seed, by iterated closure */
    u32 g = seed, prev = 0;
    while (g != prev) { prev = g; for (u32 t = g; t; t &= t - 1) g |= Sg[c][ctz(t)] & V; }
    return g;
}
static int theoremV(u32 CB, u32 CW) {
    u32 U = FULL & ~(CB | CW);
    for (int c = 0; c < 2; c++) {
        u32 C = c ? CW : CB, O = c ? CB : CW;
        for (int j = 0; j < nblk[c]; j++) { if (popc(blk[c][j]) > BMAX) continue; if ((blk[c][j] & ~O) == 0) return 0; }   /* (V1) */
        for (u32 rest = C; rest;) {                                                                            /* (V2) */
            u32 K = closure(c, C, rest & -rest), nb = 0;
            rest &= ~K;
            for (u32 t = K; t; t &= t - 1) nb |= Sg[c][ctz(t)];
            if (!(K & Tg[c]) && !(nb & ~K & U)) return 0;
        }
    }
    return 1;
}
static int anc(int c, u32 C, int t) {
    u32 V = C | 1u << t;
    for (u32 rest = V; rest;) { u32 K = closure(c, V, rest & -rest); rest &= ~K; if (!(K & (Tg[c] | 1u << t))) return 0; }
    return 1;
}
static int phi(int c, u32 C) {
    for (u32 rest = C; rest;) { u32 K = closure(c, C, rest & -rest); rest &= ~K; if (!(K & Tg[c])) return 0; }
    return hitS(c, C);
}
static u32 Hlink(int x, u32 C) {                   /* T4: refuge link of x against the opponent set C */
    int y = 1 - x; u32 H = 0;
    if (!hitS(x, FULL & ~C)) return 0;
    for (u32 r = FULL & ~C; r; r &= r - 1) {
        int t = ctz(r); u32 R = FULL & ~C & ~(1u << t);
        if (!hitS(y, C | 1u << t) || !anc(y, C, t)) continue;
        if (!anc(x, R, t)) continue;
        if (phi(x, R) && phi(y, C | 1u << t)) continue;
        H |= 1u << t;
    }
    return H;
}
#define NC 6561
static uint8_t isP[NC], Vt[NC], Lt[NC], Wt[NC]; static int lev[NC]; static u32 cB[NC], cW[NC];
static int p3n[NMAX + 1]; static int rootX; static long delviol;
static void t6_chain(int nomask) {
    int tot = p3n[n];
    for (int code = 0; code < tot; code++) {
        u32 B = 0, W = 0; int x = code;
        for (int i = 0; i < n; i++) { int d = x % 3; x /= 3; if (d == 1) B |= 1u << i; else if (d == 2) W |= 1u << i; }
        int d = popc(B | W), nx = popc(rootX == 0 ? B : W), ny = d - nx;
        cB[code] = B; cW[code] = W; lev[code] = n - d;
        isP[code] = (nx == (d + 1) / 2 && ny == d / 2);
        Vt[code] = isP[code] ? (uint8_t)theoremV(B, W) : 0;
        Lt[code] = Wt[code] = 0;
    }
    for (int k = 0; k <= n; k++) {
        if (k >= 4)                                           /* shadow of L_{k-1}: delete one stone of the last mover */
            for (int code = 0; code < tot; code++) {
                if (!isP[code] || lev[code] != k - 1 || !Lt[code]) continue;
                int d = n - (k - 1), mv = (d % 2 == 0) ? rootX : 1 - rootX, last = 1 - mv;
                for (u32 t = last ? cW[code] : cB[code]; t; t &= t - 1) {
                    int par = code - (last + 1) * p3n[ctz(t)];
                    Wt[par] = 1;
                    if (!Vt[par] && !nomask) delviol++;
                }
            }
        for (int code = 0; code < tot; code++) {
            if (!isP[code] || lev[code] != k) continue;
            int d = n - k, x = (d % 2 == 0) ? rootX : 1 - rootX, y = 1 - x;
            u32 CX = x ? cW[code] : cB[code], CY = x ? cB[code] : cW[code], U = FULL & ~(CX | CY);
            int win;
            if (k == 0) win = 0;
            else if (k == 1) win = phi(x, CX | U) && phi(y, CY);                       /* TL-1 */
            else if (k == 2) win = (Hlink(x, CY) & ~CX) != 0;                          /* TS-2 */
            else if (k == 3) {                                                         /* TS-3: mover x, opponent y */
                win = 0;
                for (u32 t = U; t && !win; t &= t - 1) {
                    int v = ctz(t), child = code + (x + 1) * p3n[v];
                    if (!Vt[child] && !nomask) continue;
                    if ((Hlink(y, CX | 1u << v) & ~CY) == 0) win = 1;
                }
            } else win = Wt[code];
            Lt[code] = nomask ? !win : (Vt[code] && !win);
        }
    }
}
static int label6(int code, int x, int v) {       /* 0 illegal, 1 winning, 2 losing */
    int child = code + (x + 1) * p3n[v];
    return !Vt[child] ? 0 : Lt[child] ? 1 : 2;
}

/* ================= driver ================= */
static uint8_t *TBL;
#define KL 9
static long long S_inst, S_w, S_pat[KL], S_valid[KL], S_lose[KL], S_lab[KL], S_mV[KL], S_mL[KL], S_mLab[KL], S_early[KL], S_frz, S_mfrz;
static long long S_rootlab, S_mroot, S_mrootval, S_b3_inst, S_b3_any, S_nm_any, S_has4, S_has5, S_Tnz, S_earlyinst;
static long long S_byn[NMAX + 1], S_bynw[NMAX + 1];

int main(int argc, char **argv) {
    p3[0] = 1; for (int i = 1; i < 20; i++) p3[i] = p3[i - 1] * 3;
    for (int i = 0; i <= NMAX; i++) p3n[i] = (int)p3[i];
    if (argc < 2) { fprintf(stderr, "usage: t6check values_3pow16.bin|- [mutants=0|1] < lines\n"); return 2; }
    int mut = argc > 2 ? atoi(argv[2]) : 0;
    if (strcmp(argv[1], "-") != 0) {
        FILE *f = fopen(argv[1], "rb");
        if (!f) { fprintf(stderr, "error: cannot open the value table %s\n", argv[1]); return 1; }
        TBL = malloc(43046721);
        if (!TBL) { fprintf(stderr, "error: out of memory\n"); return 1; }
        if (fread(TBL, 1, 43046721, f) != 43046721 || fgetc(f) != EOF) { fprintf(stderr, "error: the value table is not exactly 3^16 bytes\n"); return 1; }
        fclose(f);
    }
    static char line[4096]; char kind[4];
    static uint8_t tv[NC], tval[NC]; static u32 pbm[NC], pwm[NC];
    while (fgets(line, sizeof line, stdin)) {
        u32 bm = 0, wm = 0; long weight = 1; int mover, off, expect, rank; char *p = line;
        if (sscanf(p, "%1s%n", kind, &off) != 1) continue;
        p += off;
        long base = 0;
        if (kind[0] == 'G') {
            unsigned b, w;
            if (!TBL) { fprintf(stderr, "error: a G line needs the value table\n"); return 1; }
            sscanf(p, "%u %u %d %ld %d", &b, &w, &expect, &weight, &rank);
            bm = b; wm = w; NV = 16; VMASK = 0xFFFF;
            for (int v = 0; v < 16; v++) {
                int r = v / 4, c = v % 4; adj[v] = 0;
                if (r > 0) adj[v] |= 1u << (v - 4); if (r < 3) adj[v] |= 1u << (v + 4);
                if (c > 0) adj[v] |= 1u << (v - 1); if (c < 3) adj[v] |= 1u << (v + 1);
                base += (((bm >> v) & 1) ? 1 : ((wm >> v) & 1) ? 2 : 0) * p3[v];
            }
            mover = popc(bm) == popc(wm) ? 0 : 1;
        } else {
            char cs[64]; int m;
            sscanf(p, "%d %d %63s %d%n", &NV, &mover, cs, &m, &off); p += off;
            VMASK = (1u << NV) - 1; memset(adj, 0, sizeof adj);
            for (int v = 0; v < NV; v++) { if (cs[v] == 'B') bm |= 1u << v; else if (cs[v] == 'W') wm |= 1u << v; }
            for (int e = 0; e < m; e++) { int a, b; sscanf(p, "%d %d%n", &a, &b, &off); p += off; adj[a] |= 1u << b; adj[b] |= 1u << a; }
        }
        if (!build_signature(bm, wm)) continue;
        rootX = mover;
        /* ---- ground truth for every balanced pattern ---- */
        int tot = p3n[n];
        int eidx[MAXV];
        if (kind[0] == 'E') {
            u32 em = VMASK & ~(bm | wm); pk = 0;
            for (u32 t = em; t; t &= t - 1) { eidx[ctz(t)] = pk; pE[pk++] = ctz(t); }
            pf = calloc(p3[pk], 1);
            if (!pf) { fprintf(stderr, "error: out of memory\n"); return 1; }
            pfull(bm, wm, 0, mover);
        }
        BMAX = 4; delviol = 0;
        t6_chain(0);
        S_inst++; S_w += weight; S_byn[n]++; S_bynw[n] += weight;
        if (nrec4) S_has4++; if (nrec5) S_has5++; if (Tg[0] | Tg[1]) S_Tnz++;
        int earlyflag = 0;
        for (int code = 0; code < tot; code++) {
            if (!isP[code]) continue;
            u32 B = bm, W = wm; long idx = base, pc_ = 0;
            for (int i = 0; i < n; i++) {
                int col = (cB[code] >> i & 1) ? 1 : (cW[code] >> i & 1) ? 2 : 0;
                if (!col) continue;
                if (col == 1) B |= 1u << pts[i]; else W |= 1u << pts[i];
                if (kind[0] == 'G') idx += col * p3[pts[i]]; else pc_ += col * p3[eidx[pts[i]]];
            }
            pbm[code] = B; pwm[code] = W;
            if (kind[0] == 'G') { tval[code] = TBL[idx] != 0; tv[code] = TBL[idx]; }
            else { tval[code] = (uint8_t)phys_valid(B, W); tv[code] = tval[code] ? pf[pc_] : 0; }
        }
        for (int code = 0; code < tot; code++) {
            if (!isP[code]) continue;
            int k = lev[code], d = n - k, x = (d % 2 == 0) ? rootX : 1 - rootX;
            S_pat[k]++;
            if (Vt[code] != tval[code]) { S_mV[k]++; continue; }
            if (!tval[code]) continue;
            S_valid[k]++;
            if (tv[code] == 0) { S_mL[k]++; continue; }             /* valid but never reached by the truth search */
            if (Lt[code] != (tv[code] == 2)) S_mL[k]++;
            if (Lt[code]) S_lose[k]++;
            int anylegal = 0;
            for (u32 t = FULL & ~(cB[code] | cW[code]); t; t &= t - 1) {
                int v = ctz(t), child = code + (x + 1) * p3n[v];
                int tl = !tval[child] ? 0 : tv[child] == 2 ? 1 : 2;
                int l6 = label6(code, x, v);
                S_lab[k]++; if (tl != l6) S_mLab[k]++;
                if (k == n) { S_rootlab++; if (tl != l6) S_mroot++; }
                if (tl) anylegal = 1;
            }
            if (k >= 4 && !anylegal) { S_early[k]++; earlyflag = 1; }
            for (u32 t = Zfr; t; t &= t - 1) {                      /* frozen points must stay illegal for the mover */
                int fz = ctz(t); u32 B = pbm[code], W = pwm[code];
                if (x == 0) B |= 1u << fz; else W |= 1u << fz;
                S_frz++;
                if (phys_valid(B, W)) S_mfrz++;
            }
            if (k == n && Lt[code] != (tv[code] == 2)) S_mrootval++;
        }
        if (earlyflag) S_earlyinst++;
        if (delviol) fprintf(stderr, "deletion-closure violation\n");
        if (mut) {
            int root = 0, bad;
            BMAX = 3; t6_chain(0); bad = 0;
            if (Lt[root] != (tv[root] == 2)) bad = 1;
            for (u32 t = FULL; t; t &= t - 1) { int v = ctz(t), child = (rootX + 1) * p3n[v]; int tl = !tval[child] ? 0 : tv[child] == 2 ? 1 : 2; if (tl != label6(root, rootX, v)) bad = 1; }
            S_b3_any += bad;
            BMAX = 4; t6_chain(1); bad = 0;
            if (Lt[root] != (tv[root] == 2)) bad = 1;
            for (u32 t = FULL; t; t &= t - 1) { int v = ctz(t), child = (rootX + 1) * p3n[v]; int tl = !tval[child] ? 0 : tv[child] == 2 ? 1 : 2; if (tl != label6(root, rootX, v)) bad = 1; }
            S_nm_any += bad;
        }
        if (kind[0] == 'E') free(pf);
    }
    printf("{\n \"instances\": %lld, \"weight\": %lld,\n", S_inst, S_w);
    printf(" \"by_n\": {"); for (int i = 0; i <= NMAX; i++) printf("%s\"%d\": [%lld, %lld]", i ? ", " : "", i, S_byn[i], S_bynw[i]); printf("},\n");
    printf(" \"with_T_nonempty\": %lld, \"with_size4_false_record\": %lld, \"with_size>=5_false_record\": %lld,\n", S_Tnz, S_has4, S_has5);
    printf(" \"root_label_comparisons\": %lld, \"root_label_mismatch\": %lld, \"root_value_mismatch\": %lld,\n", S_rootlab, S_mroot, S_mrootval);
    printf(" \"instances_with_early_termination_k>=4\": %lld,\n \"frozen_point_checks\": %lld, \"frozen_point_mismatch\": %lld,\n", S_earlyinst, S_frz, S_mfrz);
    printf(" \"mutant_b3_instances_wrong_at_root\": %lld, \"mutant_nomask_instances_wrong_at_root\": %lld,\n", S_b3_any, S_nm_any);
    printf(" \"levels\": {\n");
    for (int k = 0; k < KL; k++)
        printf("  \"%d\": {\"patterns\": %lld, \"valid\": %lld, \"mover_loses\": %lld, \"labels\": %lld, \"early_terminations\": %lld, \"mismatch_validity\": %lld, \"mismatch_value\": %lld, \"mismatch_label\": %lld}%s\n",
               k, S_pat[k], S_valid[k], S_lose[k], S_lab[k], S_early[k], S_mV[k], S_mL[k], S_mLab[k], k < KL - 1 ? "," : "");
    printf(" }\n}\n");
    if (S_inst == 0) { fprintf(stderr, "error: no instance was read\n"); return 1; }
    return 0;
}
