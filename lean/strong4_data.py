#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""strong4_data.py -- 강해결 증명서 (certificates/strong4_full/certificate.txt) 를 읽어
Lean 쪽 자료 (정규형 열쇠, 엔트리, T6 단말) 를 계산한다.  증명서는 읽기만 한다.

Lean 정의와 같은 식을 쓴다 (NoGo4/Basic.lean 의 flipV / flipH / transp, NoGo4/D8Canon.lean 의 key / canonKey).
이 모듈이 틀려도 Lean 정리는 틀리지 않는다: 생성된 자료는 전부 커널이 검사한다.
"""
import os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "..", "certificates", "strong4_full", "certificate.txt")
FULL = 0xFFFF

def flipV(x): return ((x & 0x000F) << 12) | ((x & 0x00F0) << 4) | ((x >> 4) & 0x00F0) | ((x >> 12) & 0x000F)
def flipH(x): return ((x & 0x1111) << 3) | ((x & 0x2222) << 1) | ((x >> 1) & 0x2222) | ((x >> 3) & 0x1111)
def transp(x):
    return ((x & 0x8421) | ((x & 0x0842) << 3) | ((x >> 3) & 0x0842) | ((x & 0x0084) << 6) | ((x >> 6) & 0x0084)
            | ((x & 0x0008) << 9) | ((x >> 9) & 0x0008))
def rev16(x): return flipH(flipV(x))
IMG = [lambda x: x, flipV, flipH, rev16, transp, lambda x: flipV(transp(x)), lambda x: flipH(transp(x)),
       lambda x: rev16(transp(x))]

def key(b, w, blk): return b + 65536 * w + (4294967296 if blk else 0)
def unkey(k): return k % 65536, (k // 65536) % 65536, k >= 4294967296

def canon(b, w, blk):
    """(정규형 열쇠, 그 상을 주는 k)"""
    best = None
    for k, f in enumerate(IMG):
        c = key(f(b), f(w), blk)
        if best is None or c < best[0]: best = (c, k)
    return best

def nbr(x): return (((x & 0xEEEE) >> 1) | ((x & 0x7777) << 1) | (x >> 4) | ((x << 4) & FULL))

def alive(st, e):
    x = st & nbr(e)
    while True:
        y = x | (nbr(x) & st)
        if y == x: break
        x = y
    return x == st

def valid(b, w):
    e = FULL ^ (b | w)
    return alive(b, e) and alive(w, e)

def legal(b, w, blk, q):
    if (b | w) >> q & 1: return False
    return valid(b | 1 << q, w) if blk else valid(b, w | 1 << q)

def put(b, w, blk, q): return (b | 1 << q, w) if blk else (b, w | 1 << q)

def active(b, w):
    return sum(1 << q for q in range(16) if legal(b, w, True, q) or legal(b, w, False, q))

def popc(x): return bin(x).count("1")

def parse_board(s):
    rows = s.split("/")
    b = w = 0
    for i, row in enumerate(rows):
        r = 3 - i
        for c, ch in enumerate(row):
            if ch == "B": b |= 1 << (4 * r + c)
            elif ch == "W": w |= 1 << (4 * r + c)
            else: assert ch == "."
    return b, w

def unsq(s): return 4 * (int(s[1]) - 1) + "abcd".index(s[0])

def read_cert():
    """엔트리 목록: (rank, b, w, blk, 값, 수) -- 증명서에 적힌 방향 그대로.  값: True = 선수 승."""
    out = []
    for line in open(CERT, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"): continue
        t = line.split()
        rank, (b, w) = int(t[0]), parse_board(t[1])
        assert t[2] == "->" and popc(b | w) == rank
        if t[3] == "W": out.append((rank, b, w, rank % 2 == 0, True, unsq(t[4])))
        else: assert t[3] == "L"; out.append((rank, b, w, rank % 2 == 0, False, None))
    return out

class Data:
    """Lean 쪽 방향 (정규형 열쇠가 최소인 상) 으로 옮긴 표.
    entries[r] : {열쇠: 값}   값 0 = 선수 패, m+1 = 선수 승 (m 은 이기는 수)
    leaves[r]  : {열쇠: 값}   값 0 = 선수 패, 1 = 선수 승   (r 은 단말 판의 돌 수)
    fallback   : 표에도 단말에도 없고 돌이 8개 미만인 합법 자식의 수 (닫힘 검사에서 small 을 직접 계산)"""
    def __init__(self):
        raw = read_cert()
        self.entries = {r: {} for r in range(8)}
        for rank, b, w, blk, win, mv in raw:
            ck, k = canon(b, w, blk)
            if win:
                m = IMG[k](1 << mv).bit_length() - 1
                self.entries[rank][ck] = m + 1
            else:
                self.entries[rank][ck] = 0
        assert sum(len(v) for v in self.entries.values()) == len(raw)
        self.leaves = {r: {} for r in range(1, 9)}
        self.fallback = 0
        self.edges_leaf = self.edges_entry = 0
        for r in range(8):
            nxt = self.entries[r + 1] if r < 7 else {}
            for k, v in self.entries[r].items():
                b, w, blk = unkey(k)
                for q in range(16):
                    if not legal(b, w, blk, q): continue
                    cb, cw = put(b, w, blk, q)
                    ck = canon(cb, cw, not blk)[0]
                    needed = (v == 0) or (v == q + 1)
                    if ck in nxt:
                        if needed:
                            self.edges_entry += 1
                            assert (nxt[ck] != 0) == (v == 0), "값이 맞지 않는다"
                        continue
                    if needed:
                        self.edges_leaf += 1
                        x = 1 if v == 0 else 0
                        assert self.leaves[r + 1].setdefault(ck, x) == x, "단말 값이 엇갈린다"
                    elif r + 1 < 8 and ck not in self.leaves[r + 1]:
                        self.fallback += 1          # 나중에 단말로 들어올 수도 있다 (상한)

if __name__ == "__main__":
    import time
    t0 = time.time()
    d = Data()
    print("entries by rank:", {r: len(v) for r, v in d.entries.items()}, "total", sum(len(v) for v in d.entries.values()))
    print("leaves by rank :", {r: len(v) for r, v in d.leaves.items()}, "total", sum(len(v) for v in d.leaves.values()))
    print("value edges to entries %d, to leaves %d; closure-only small children (upper bound) %d" % (
        d.edges_entry, d.edges_leaf, d.fallback))
    print("leaf values:", {r: (sum(1 for x in v.values() if x), sum(1 for x in v.values() if not x)) for r, v in d.leaves.items()})
    print("%.1f s" % (time.time() - t0))
