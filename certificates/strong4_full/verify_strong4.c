/* verify_strong4.c — NoGo 4x4 강해결 인증 증명서의 독립 검증기 (표준 C 단일 파일).
 *
 * 증명서(certificate.txt): 빈 판에서 도달 가능한 rank 0–7 국면 가운데 |A| >= 9 인 모든 D8 대표형의 값.
 *     <rank> <판> -> W <수>     선수 승. <수>는 합법이고, 그 자식에서 상대(다음 선수)가 진다.
 *     <rank> <판> -> L          선수 패. 모든 합법수의 자식에서 상대가 이긴다.
 *   판: 4행(위)/3행/2행/1행(아래), 각 행은 a열..d열. 'B' 흑, 'W' 백, '.' 빈점. 좌표 a1 = a열 1행.
 *
 * 이 검증기는
 *   - 오라클 값표(values_3pow16.bin), tools/ 의 코드, 외부 라이브러리를 쓰지 않는다.
 *   - 게임 트리 탐색(미니맥스)을 하지 않는다. 자식의 값은 "증명서에 적힌 값"이거나 "T6 가 주는 값"뿐이다.
 *
 * 검사 항목 (README.md 와 같은 번호)
 *   1. 파싱 엄격성: 형식, 2글자 좌표(a1–d4), 중복 판.
 *   2. 도달 완전성: 빈 판에서 rank 7 까지 합법 착수로 닿는 모든 D8 대표형을 직접 열거하고(순방향 열거, 값 판단 없음),
 *      |A| >= 9 인 것이 빠짐없이 증명서에 있음을 확인한다. 증명서의 모든 판이 그 열거 안에 있음도 확인한다.
 *   3. 국면 정합성: 유효한 판, 돌 수 = rank, 차례 일치, D8 대표형, |A| >= 9.
 *   4. 값 인증: W v — v 합법, 자식이 증명서의 L 노드이거나 (|A| <= 8) T6 으로 선수 패.
 *               L   — 모든 합법수의 자식이 증명서의 W 노드이거나 (|A| <= 8) T6 으로 선수 승.
 *      T6 은 Σ8+ 서명만 읽는 상향식 집합 연산이다 (T6 원문 §1–§4). 수준 1–3 에서는 T4 의 닫힌식과
 *      그림자 형태 V_k \ ∂L_{k-1} 이 같은 집합인지 매번 교차 확인한다.
 *   5. 비순환성: 자식의 rank 는 언제나 rank + 1 이다 (돌 수로 정해지고, 항목 3 이 증명서의 rank 표기를 묶는다).
 *
 * 빌드: gcc -O2 -std=c99 -o verify_strong4 verify_strong4.c
 * 사용: verify_strong4 [certificate.txt]
 * (VERIFY_NO_MAIN 을 정의하면 main 없이 컴파일된다. 자체 점검 selftest_t6.c 가 함수만 가져다 쓴다.)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NCODE 43046721                 /* 3^16 */
#define BLACK 0
#define WHITE 1

static unsigned char POP[65536];       /* 16비트 마스크의 원소 수 */
static int T3[65536];                  /* sum 3^p over p in mask */
static unsigned short IMG[8][65536];   /* D8 대칭 g 에 의한 마스크의 상 */
static int T1[256];                    /* 활성점(<= 8) 마스크의 3진 가중합 */

static int lowidx(unsigned m) { int i = 0; while (!(m & 1u)) { m >>= 1; i++; } return i; }

/* ---------------- 규칙 (포획·자살 금지, 패스 없음) ---------------- */
/* 칸 p = (행-1)*4 + (열 번호).  이웃 집합: 위·아래(±4), 좌·우(±1, 행을 넘지 않게) */
static unsigned nbr(unsigned m) {
    return ((m << 4) | (m >> 4) | ((m & 0x7777u) << 1) | ((m & 0xEEEEu) >> 1)) & 0xFFFFu;
}
static unsigned group_of(unsigned seed, unsigned stones) {      /* seed 를 품은 군 */
    unsigned g = seed, ng;
    for (;;) { ng = (g | nbr(g)) & stones; if (ng == g) return g; g = ng; }
}
static int valid_pos(unsigned bm, unsigned wm) {                /* 유효: 모든 군에 활로가 있다 */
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
static unsigned legal_mask(unsigned bm, unsigned wm, int colour) {   /* 합법 <=> 둔 뒤의 판이 유효 */
    unsigned e = 0xFFFFu & ~(bm | wm), out = 0, t;
    for (t = e; t; t &= t - 1) {
        unsigned b = t & (0u - t);
        if (colour == BLACK ? valid_pos(bm | b, wm) : valid_pos(bm, wm | b)) out |= b;
    }
    return out;
}

/* ---------------- D8 대표형 ---------------- */
static int canon(unsigned bm, unsigned wm, unsigned *cb, unsigned *cw) {   /* 3진 부호가 가장 작은 상 */
    int best = -1, g;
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

/* ---------------- R+ 자료와 서명 Σ8+ (T2 §2, T3 머리말, T6 §2) ---------------- */
typedef struct {
    int n, mover;
    unsigned S[2][8];          /* 지지 그래프 S_c (활성점 0..n-1) */
    unsigned B[2][32]; int nb[2];   /* 크기 4 이하 거짓 기록족 */
    unsigned T[2];             /* 안전점 */
} Sig;

/* 활성점 수 |A| 를 돌려준다. |A| <= 8 이면 서명을 채운다. */
static int make_sig(unsigned bm, unsigned wm, int mover, Sig *s) {
    unsigned e = 0xFFFFu & ~(bm | wm);
    unsigned A = legal_mask(bm, wm, BLACK) | legal_mask(bm, wm, WHITE);   /* 활성점 */
    unsigned Z = e & ~A, t;                                               /* 고정점 Fr(P) */
    int idx[16], pts[16], n = 0, c, i, j;
    for (t = A; t; t &= t - 1) { int p = lowidx(t); idx[p] = n; pts[n++] = p; }
    if (n > 8) return n;
    s->n = n; s->mover = mover;
#define LOC(dst, mask) do { unsigned _m = (mask), _r = 0; for (; _m; _m &= _m - 1) _r |= 1u << idx[lowidx(_m)]; (dst) = _r; } while (0)
    {
        unsigned gamma[8], touch = 0;
        for (i = 0; i < n; i++) {
            LOC(gamma[i], nbr(1u << pts[i]) & A);                          /* Γ = G[A] */
            if (nbr(1u << pts[i]) & Z) touch |= 1u << i;                   /* 고정점에 이웃한 활성점 */
        }
        for (c = 0; c < 2; c++) {
            unsigned st = c ? wm : bm, rest = st;
            for (i = 0; i < n; i++) s->S[c][i] = gamma[i];
            s->T[c] = touch; s->nb[c] = 0;
            while (rest) {
                unsigned g = group_of(rest & (0u - rest), st), lib = nbr(g) & e, rec;
                rest &= ~g;
                if (lib & Z) { LOC(rec, lib & A); s->T[c] |= rec; }        /* 참 군: 활로의 활성점은 안전점 */
                else {                                                     /* 거짓 군: 활로 집합이 거짓 기록 */
                    unsigned x;
                    LOC(rec, lib);
                    for (x = rec; x; x &= x - 1) s->S[c][lowidx(x)] |= rec & ~(x & (0u - x));   /* 지지 간선: 모든 기록 */
                    if (POP[rec] <= 4) {                                   /* 집합으로는 크기 4 이하만 */
                        int dup = 0;
                        for (j = 0; j < s->nb[c]; j++) if (s->B[c][j] == rec) dup = 1;
                        if (!dup) s->B[c][s->nb[c]++] = rec;
                    }
                }
            }
        }
    }
#undef LOC
    return n;
}

/* ---------------- T6: Σ8+ 만 읽는 상향식 집합 연산 ---------------- */
static const Sig *G; static unsigned FULL;
static long t6_internal_errors = 0;    /* T6.1(a) 전제 위반 또는 닫힌식/그림자 불일치 (있으면 안 된다) */

static int hit(int c, unsigned W) {                    /* hit_c(W): 모든 거짓 c 기록이 W 와 만난다 */
    int j;
    if (POP[FULL & ~W] > 4) t6_internal_errors++;      /* T6.1(a): 여집합이 4점 이하일 때만 B_c 로 판정된다 */
    for (j = 0; j < G->nb[c]; j++) if (!(G->B[c][j] & W)) return 0;
    return 1;
}
/* S_c[C] 의 성분을 하나씩 꺼낸다. *rest 에서 그 성분을 지우고, 성분과 그 S_c 이웃(성분 밖)을 돌려준다. */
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
static int theorem_v(unsigned CB, unsigned CW) {       /* 정리 V: (V1) ∧ (V2), 두 색 */
    unsigned U = FULL & ~(CB | CW);
    int c;
    for (c = 0; c < 2; c++) {
        unsigned C = c ? CW : CB, rest = C, nb, g;
        if (!hit(c, C | U)) return 0;                                      /* (V1) */
        while (rest) { g = next_comp(c, C, &rest, &nb); if (!(g & G->T[c]) && !(nb & U)) return 0; }   /* (V2) */
    }
    return 1;
}
static unsigned link_of(int x, unsigned C) {           /* 피난점 링크 H_x(C) (T4 §3). C 는 상대 y 의 집합 */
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

static unsigned char inV[9][6561], inL[9][6561];       /* 수준 k 의 V_k, L_k (패턴 (M,O) 의 3진 부호로 색인) */

/* T6 정리 (4): 루트 패턴 (∅, ∅) ∈ L_n  <=>  선수가 진다.  1 = 선수 패, 0 = 선수 승 */
static int t6_mover_loses(const Sig *s) {
    int n = s->n, X = s->mover, k;
    unsigned M, O;
    G = s; FULL = (1u << n) - 1u;
    for (k = 0; k <= n; k++) {
        int d = n - k, a = d / 2, b = d - a;           /* |M| = floor(d/2), |O| = ceil(d/2) */
        int m = (d % 2 == 0) ? X : 1 - X;              /* 수준 k 의 선수 */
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
                shadow = 1;                            /* 그림자 형태: (M,O) ∈ V_k \ ∂L_{k-1} */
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
/* ---------------- 증명서 ---------------- */
static unsigned char *cert;            /* 0 없음, 1 L, 2 + v : W v      (D8 대표형의 3진 부호로 색인) */
static unsigned char *flag;            /* 비트 0: 순방향 열거에서 도달, 비트 1: T6 계산됨, 비트 2: T6 결과 = 선수 패 */
typedef struct { unsigned short bm, wm; int line; } Node;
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
/* 자식 (cb, cw; 선수 cm) 에서 선수가 지는가: 1 패, 0 승, -1 판정 불가(오류) */
static int child_loses(unsigned cb, unsigned cw, int cm) {
    unsigned b, w;
    int code = canon(cb, cw, &b, &w);
    static Sig s;
    if (cert[code]) { st_edges_node++; return cert[code] == 1; }           /* 증명서의 노드: 적힌 값 */
    if (!(flag[code] & 2)) {
        int n = make_sig(b, w, cm, &s);
        if (n > 8) return -1;                                              /* |A| >= 9 인데 증명서에 없다 */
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

    /* ---- 검사 1, 3: 읽기와 국면 정합성 ---- */
    f = fopen(path, "rb");
    if (!f) { printf("cannot open %s\n", path); return 2; }
    while (fgets(line, sizeof line, f)) {
        size_t len = strlen(line);
        unsigned bm = 0, wm = 0, cb, cw;
        int rank, k, bad = 0, mv = -1, isW = 0, code;
        ln++;
        while (len && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
        if (len == 0 || line[0] == '#') continue;
        /* 형식:  d SP bbbb/bbbb/bbbb/bbbb SP - > SP (L | W SP xy)      길이 26 또는 29 */
        if (!(len == 26 || len == 29) || line[0] < '0' || line[0] > '7' || line[1] != ' ' || line[21] != ' '
            || line[22] != '-' || line[23] != '>' || line[24] != ' ') bad = 1;
        for (k = 0; k < 19 && !bad; k++) {
            char ch = line[2 + k];
            if (k % 5 == 4) { if (ch != '/') bad = 1; }
            else {
                int row = 3 - k / 5, col = k % 5;
                if (ch == 'B') bm |= 1u << (row * 4 + col);
                else if (ch == 'W') wm |= 1u << (row * 4 + col);
                else if (ch != '.') bad = 1;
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
        if (nnodes >= 200000) { printf("too many nodes\n"); return 2; }
        nodes[nnodes].bm = (unsigned short)bm; nodes[nnodes].wm = (unsigned short)wm; nodes[nnodes].line = (int)ln; nnodes++;
        by_rank[rank][isW]++;
    }
    fclose(f);

    /* ---- 검사 2: 도달 완전성 (빈 판에서 rank 7 까지 합법 착수로 닿는 D8 대표형의 순방향 열거) ---- */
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

    /* ---- 검사 4, 5: 값 인증 ---- */
    for (i = 0; i < nnodes; i++) {
        unsigned bm = nodes[i].bm, wm = nodes[i].wm, t;
        int rank = POP[bm | wm], m = rank % 2;                 /* 선수: rank 짝수 = 흑 */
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
