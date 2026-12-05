/* selftest_t6.c -- self-check of the verifier's T6 implementation against the solver's table of values
 * (a diagnostic measurement that uses the table).
 * It is not used when the verifier (verify_strong4.c) runs.  It takes only the functions of verify_strong4.c
 * and checks  t6_mover_loses == (the table says the mover loses)  on every D8 representative of the
 * reachable 4x4 positions with |A| <= 8.
 * Build: gcc -O2 -std=c99 -o selftest_t6 selftest_t6.c
 * Usage: selftest_t6 ../../data/orbits_all.bin ../../data/values_3pow16.bin
 */
#define VERIFY_NO_MAIN
#include "verify_strong4.c"
int main(int argc, char **argv) {
    FILE *f; unsigned char *tbl; unsigned char rec[8];
    long n = 0, in_domain = 0, mismatch = 0, byn[9] = {0};
    int i;
    static Sig s;
    if (argc < 3) { printf("usage: selftest_t6 orbits_all.bin values_3pow16.bin\n"); return 2; }
    init_tables();
    tbl = (unsigned char *)malloc(NCODE);
    f = fopen(argv[2], "rb"); if (!f || fread(tbl, 1, NCODE, f) != NCODE) { printf("cannot read value table\n"); return 2; } fclose(f);
    f = fopen(argv[1], "rb"); if (!f) { printf("cannot read orbits\n"); return 2; }
    while (fread(rec, 1, 8, f) == 8) {
        long id = (long)rec[0] | ((long)rec[1] << 8) | ((long)rec[2] << 16) | ((long)rec[3] << 24), x = id;
        unsigned bm = 0, wm = 0; int p, k;
        for (p = 0; p < 16; p++) { int d = (int)(x % 3); x /= 3; if (d == 1) bm |= 1u << p; else if (d == 2) wm |= 1u << p; }
        n++;
        k = make_sig(bm, wm, POP[bm] == POP[wm] ? BLACK : WHITE, &s);
        if (k > 8) continue;
        in_domain++; byn[k]++;
        if (t6_mover_loses(&s) != (tbl[id] == 2)) mismatch++;
    }
    fclose(f);
    printf("orbits %ld, with |A| <= 8: %ld, T6 vs value table mismatches: %ld, T6 internal errors: %ld\n", n, in_domain, mismatch, t6_internal_errors);
    printf("by |A|:"); for (i = 0; i <= 8; i++) printf(" %d:%ld", i, byn[i]); printf("\n");
    return mismatch || t6_internal_errors ? 1 : 0;
}
