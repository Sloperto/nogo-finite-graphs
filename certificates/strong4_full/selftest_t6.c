/* selftest_t6.c -- self-check of the verifier's T6 implementation against the solver's table of values
 * (a diagnostic measurement that uses the table).
 * It is not used when the verifier (verify_strong4.c) runs.  It takes only the functions of verify_strong4.c
 * and checks  t6_mover_loses == (the table says the mover loses)  on every D8 representative of the
 * reachable 4x4 positions with |A| <= 8.
 * Build: gcc -O2 -std=c99 -o selftest_t6 selftest_t6.c
 * Usage: selftest_t6 ../../data/orbits_all.bin ../../data/values_3pow16.bin
 * Exit status 0 only if both files are complete (a table of exactly 3^16 bytes, a whole number of 8-byte
 * orbit records), at least one orbit lies in the domain, and there is no mismatch and no internal error.
 */
#define VERIFY_NO_MAIN
#include "verify_strong4.c"
int main(int argc, char **argv) {
    FILE *f; unsigned char *tbl; unsigned char rec[8];
    long n = 0, in_domain = 0, mismatch = 0, bad_id = 0, byn[9] = {0};
    size_t got;
    int i;
    static Sig s;
    if (argc < 3) { printf("usage: selftest_t6 orbits_all.bin values_3pow16.bin\n"); return 2; }
    init_tables();
    tbl = (unsigned char *)malloc(NCODE);
    if (!tbl) { printf("FAIL: out of memory\n"); return 1; }
    f = fopen(argv[2], "rb");
    if (!f) { printf("FAIL: cannot open value table %s\n", argv[2]); return 1; }
    if (fread(tbl, 1, NCODE, f) != NCODE || fgetc(f) != EOF) { printf("FAIL: value table is not exactly %ld bytes\n", (long)NCODE); fclose(f); return 1; }
    fclose(f);
    f = fopen(argv[1], "rb");
    if (!f) { printf("FAIL: cannot open orbit file %s\n", argv[1]); return 1; }
    while ((got = fread(rec, 1, 8, f)) == 8) {
        long id = (long)rec[0] | ((long)rec[1] << 8) | ((long)rec[2] << 16) | ((long)rec[3] << 24), x = id;
        unsigned bm = 0, wm = 0; int p, k;
        if (id < 0 || id >= (long)NCODE) { bad_id++; continue; }
        for (p = 0; p < 16; p++) { int d = (int)(x % 3); x /= 3; if (d == 1) bm |= 1u << p; else if (d == 2) wm |= 1u << p; }
        n++;
        k = make_sig(bm, wm, POP[bm] == POP[wm] ? BLACK : WHITE, &s);
        if (k > 8) continue;
        in_domain++; byn[k]++;
        if (t6_mover_loses(&s) != (tbl[id] == 2)) mismatch++;
    }
    if (ferror(f)) { printf("FAIL: read error in orbit file\n"); fclose(f); return 1; }
    fclose(f);
    printf("orbits %ld, with |A| <= 8: %ld, T6 vs value table mismatches: %ld, T6 internal errors: %ld\n", n, in_domain, mismatch, t6_internal_errors);
    printf("by |A|:"); for (i = 0; i <= 8; i++) printf(" %d:%ld", i, byn[i]); printf("\n");
    if (got != 0) { printf("FAIL: orbit file ends with a truncated record of %ld bytes\n", (long)got); return 1; }
    if (bad_id) { printf("FAIL: %ld orbit records with an out-of-range position id\n", bad_id); return 1; }
    if (n == 0 || in_domain == 0) { printf("FAIL: no orbit with |A| <= 8 was checked\n"); return 1; }
    if (mismatch || t6_internal_errors) { printf("FAIL\n"); return 1; }
    printf("PASS\n");
    return 0;
}
