#!/usr/bin/env python3
"""audit_tokens.py -- token audit of the Lean sources.

Searches every .lean file below this directory (build output in .lake/ excluded) for the tokens

    sorry  sorryAx  admit  axiom  native_decide  unsafe  implemented_by  extern  partial
    trustCompiler  ofReduceBool  skipKernelTC  noncomputable

as whole words (13 tokens).  This is a literal source scan complementing `#print axioms`: it checks
that none of these tokens appear outside comments in the project's own `.lean` files, while kernel
`#print axioms` checks (see `check_axioms.py`) verify the transitive axiom dependencies of each
audited theorem.  The script prints, per token, the number of occurrences in the raw text and the
number outside comments, and exits with status 1 unless the number outside comments is 0 for every
token.

Usage: python audit_tokens.py [-v] [--selftest]   (-v lists every raw occurrence; --selftest runs parser regression tests)
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOKENS = ["sorry", "sorryAx", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
          "extern", "partial", "trustCompiler", "ofReduceBool", "skipKernelTC", "noncomputable"]
# A token counts as a whole word if it is not continued by a letter, a digit, an underscore or a prime.
WORD = {t: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(t) + r"(?![A-Za-z0-9_'])") for t in TOKENS}


def _char_literal_end(s, i):
    """If s[i] starts a Lean character literal (not an identifier prime), return the index just past
    its closing single quote; otherwise return -1."""
    n = len(s)
    if s[i] != "'" or (i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'\u00bb")):
        return -1
    if i + 2 < n and s[i + 1] not in ("\\", "'", "\n") and s[i + 2] == "'":
        return i + 3
    if i + 3 < n and s[i + 1] == "\\":
        esc = s[i + 2]
        if esc == "x" and i + 5 < n and s[i + 5] == "'":
            return i + 6
        if esc == "u" and i + 7 < n and s[i + 7] == "'":
            return i + 8
        if esc != "\n" and s[i + 3] == "'":
            return i + 4
    return -1


def strip_comments(s):
    """Replace Lean comments by blanks: line comments `-- ...` and nested block comments `/- ... -/`
    (doc comments included).  A top-level block comment emits a separating space and keeps newlines so
    adjacent tokens cannot merge and line numbers remain accurate.  String literals, character literals
    and guillemet-quoted identifiers (`\u00ab...\u00bb`) are kept verbatim so comment markers inside them
    are ignored.  Raises ValueError on an unclosed block comment, string literal, or quoted identifier."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if s.startswith("/-", i):
            if depth == 0:
                out.append(" ")
            depth += 1; i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            if s[i] == "\n": out.append("\n")
            i += 1
        elif s[i] == "\u00ab":
            j = s.find("\u00bb", i + 1)
            if j < 0:
                raise ValueError("unclosed guillemet-quoted identifier")
            out.append(s[i:j + 1]); i = j + 1
        elif s.startswith("--", i):
            j = s.find("\n", i); i = n if j < 0 else j
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                raise ValueError("unclosed string literal")
            out.append(s[i:j + 1]); i = j + 1
        elif s[i] == "'":
            end = _char_literal_end(s, i)
            if end > 0:
                out.append(s[i:end]); i = end
            else:
                out.append(s[i]); i += 1
        else:
            out.append(s[i]); i += 1
    if depth != 0:
        raise ValueError("unclosed block comment")
    return "".join(out)


def selftest():
    cases = [
        ("block comment between tokens", "theorem t : True := by/- x -/sorry", {"sorry": 1}),
        ("nested block comment between tokens", "theorem t : True := by/- a /- b -/ c -/sorry", {"sorry": 1}),
        ("doc comment before token", "theorem t : True := by/-- doc -/native_decide", {"native_decide": 1}),
        ("token truly inside block comment", "theorem t : True := by /- sorry -/ trivial", {"sorry": 0}),
        ("quoted comment markers before token", 'def s := "/- not a comment -/"\ntheorem t := sorry', {"sorry": 1}),
        ("line comment then token on next line", "theorem t : True := by -- sorry\n  admit", {"sorry": 0, "admit": 1}),
        ("guillemet-quoted identifier containing --",
         "def \u00aba--b\u00bb : Nat := 1\ntheorem t : True := by\n  have h : Nat := \u00aba--b\u00bb; sorry",
         {"sorry": 1}),
        ("character literal quote before line comment",
         'def c : Char := \'"\' -- " /-\ntheorem t : True := by sorry',
         {"sorry": 1}),
        ("escaped character literal and identifier prime",
         "def c' : Char := '\\\"' -- \" /-\ndef d : Char := '\\\\'\ntheorem t' : True := by sorry",
         {"sorry": 1}),
    ]
    for label, src, expected in cases:
        stripped = strip_comments(src)
        for tok, want in expected.items():
            got = len(WORD[tok].findall(stripped))
            if got != want:
                print("SELFTEST FAIL (%s): token %s got %d, expected %d (stripped=%r)" % (label, tok, got, want, stripped))
                return 1
    for label, bad_src in [
        ("unclosed block comment", "theorem t := /- sorry"),
        ("unclosed string literal", 'def s := "abc'),
    ]:
        try:
            strip_comments(bad_src)
        except ValueError:
            pass
        else:
            print("SELFTEST FAIL (%s): expected ValueError" % label)
            return 1
    print("selftest: PASS (%d cases + 2 malformed checks)" % len(cases))
    return 0


def main():
    if "--selftest" in sys.argv[1:]:
        return selftest()
    verbose = "-v" in sys.argv[1:]
    files = []
    for dp, dn, fn in os.walk(HERE):
        dn[:] = sorted(d for d in dn if d != ".lake")
        files += [os.path.join(dp, f) for f in sorted(fn) if f.endswith(".lean")]
    raw = dict.fromkeys(TOKENS, 0)
    code = dict.fromkeys(TOKENS, 0)
    lines = 0
    for p in files:
        with open(p, encoding="utf-8", newline="") as f:
            s = f.read()
        lines += s.count("\n")
        c = strip_comments(s)
        rel = os.path.relpath(p, HERE).replace(os.sep, "/")
        for t in TOKENS:
            raw[t] += len(WORD[t].findall(s))
            hits = [m.start() for m in WORD[t].finditer(c)]
            code[t] += len(hits)
            for h in hits:
                print("OUTSIDE COMMENTS: %s:%d: %s" % (rel, c.count("\n", 0, h) + 1, t))
            if verbose:
                for m in WORD[t].finditer(s):
                    ln = s.count("\n", 0, m.start()) + 1
                    print("raw: %s:%d: %s" % (rel, ln, s.split("\n")[ln - 1].strip()[:140]))
    print("lean files: %d   lines: %d" % (len(files), lines))
    print("%-16s %6s %18s" % ("token", "raw", "outside comments"))
    for t in TOKENS:
        print("%-16s %6d %18d" % (t, raw[t], code[t]))
    total = sum(code.values())
    print("total            %6d %18d" % (sum(raw.values()), total))
    print("result:", "PASS (0 occurrences outside comments)" if total == 0 else "FAIL")
    return 0 if total == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
