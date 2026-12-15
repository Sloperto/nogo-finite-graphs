"""Lower bound for the Section 7.2 weak certificate format. Standard library only.
First verify certificates/strong4_full/certificate.txt at the reviewed commit.
Use Python 3.10+ without -O. Pass the path of that repository as argv[1].
The weight file is untrusted. All inequalities use integers.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import sys

if not __debug__:
    raise RuntimeError("run without -O")
here = Path(__file__).resolve().parent
strong = (Path(sys.argv[1]) / 'certificates/strong4_full/certificate.txt').read_bytes()
assert hashlib.sha256(strong).hexdigest() == '56d8b51259add5b58aa99d026132417ea80b6d011dda89316d973a2f52edf370'

# Board pairs are black and white bitmasks, with a1 at bit 0. Side 0 is Black.
V = range(16)
N = [sum(1 << j for j in V if abs(i//4-j//4)+abs(i%4-j%4)==1) for i in V]
def bits(mask):
    while mask:
        p = (mask & -mask).bit_length()-1
        yield p
        mask ^= 1 << p

def parse(s):
    a = ''.join(reversed(s.split('/')))
    return tuple(sum(1 << i for i in V if a[i]==c) for c in 'BW')

def show(p):
    s = ''.join('B' if p[0]>>i & 1 else 'W' if p[1]>>i & 1 else '.' for i in V)
    return '/'.join(s[i:i+4] for i in (12,8,4,0))

def sq(i):
    return 'abcd'[i%4]+str(1+i//4)

def rank(p):
    return (p[0]|p[1]).bit_count()

def transform(i,k):
    y,x = divmod(i,4)
    if k&1: x = 3-x
    if k&2: y = 3-y
    if k&4: x,y = y,x
    return 4*y+x

D8 = [tuple(transform(i,k) for i in V) for k in range(8)]
mirrors = [s for s in D8 if all(s[i]!=i and s[s[i]]==i for i in V)]
assert len(mirrors)==3
@lru_cache(None)
def image(mask,s):
    return sum(1 << s[i] for i in bits(mask))

@lru_cache(None)
def code(mask):
    return sum(3**i for i in bits(mask))

def canon(p):
    return min(((image(p[0],s),image(p[1],s)) for s in D8),
               key=lambda t: code(t[0])+2*code(t[1]))

loss = {}
for line in strong.decode().splitlines():
    if line.startswith('#'):
        continue
    a = line.split()
    loss[parse(a[1])] = a[3]=='L'
assert len(loss)==70036

def valid(p):
    empty = 65535 ^ (p[0]|p[1])
    for left in p:
        while left:
            todo = left & -left
            free = False
            while todo:
                q = todo & -todo
                left ^= q
                neighbours = N[q.bit_length()-1]
                free |= bool(neighbours & empty)
                todo = (todo ^ q) | (neighbours & left)
            if not free:
                return False
    return True

def put(p,i,c):
    return (p[0],p[1]|(1<<i)) if c else (p[0]|(1<<i),p[1])

@lru_cache(None)
def moves(p,c):
    return tuple(i for i in bits(65535 ^ (p[0]|p[1])) if valid(put(p,i,c)))

def small(p):
    return len(set(moves(p,0)).union(moves(p,1)))<=8

@lru_cache(None)
def loses(p,c):
    return not any(loses(put(p,i,c),1-c) for i in moves(p,c))

@lru_cache(None)
def safe_mirror(p,s):
    if image(p[0],s)!=p[1]:
        return False
    for i in moves(p,0):
        after = put(p,i,0)
        if s[i] not in moves(after,1) or not safe_mirror(put(after,s[i],1),s):
            return False
    return True

def options(p):
    assert not loss[p]
    for i in moves(p,1):
        t = put(p,i,1)
        if small(t):
            if loses(t,0):
                yield i,set()
        elif loss[canon(t)]:
            if any(safe_mirror(t,s) for s in mirrors):
                yield i,set()
            else:
                replies = [put(t,j,0) for j in moves(t,0)]
                yield i,{canon(q) for q in replies if not small(q)}

front = {canon(put((0,0),i,0)) for i in moves((0,0),0)}
forced = set(front)
opts = {}
for r in (1,3,5):
    nxt = set()
    for p in sorted(front):
        assert rank(p)==r
        opts[p] = list(options(p))
        sets = [S for _,S in opts[p]]
        assert sets
        nxt.update(*sets)
        if p in forced:
            forced.update(set.intersection(*sets))
    front = nxt
    print('rank',r+2,'possible',len(nxt),'forced',len(nxt&forced))
assert len(forced)==323
# The supplied file splits two binary decisions. Each leaf assigns nonnegative
# integer charges in HALF units to (parent, child) incidences. No solver needed.
def check(t, restrictions):
    if isinstance(t,dict):
        P=tuple(t['position'])
        i=t['index']
        assert i in (0,1) and P in forced and P not in restrictions
        assert len(opts[P])==2
        print('split',P,show(P),'select',sq(opts[P][i][0]),'or',sq(opts[P][1-i][0]))
        return min(check(t['exclude'],{**restrictions,P:1-i}),
                   check(t['select'],{**restrictions,P:i}))
    W={};incoming=Counter()
    for b,w,x,z,k in t:
        P,Q=(b,w),(x,z)
        assert type(k) is int and k>0 and Q not in forced and (P,Q) not in W
        assert any(Q in a[1] for a in opts[P])
        W[P,Q]=k;incoming[Q]+=k
    def spend(P):
        if rank(P)==7:return 0
        choices=[opts[P][restrictions[P]]] if P in restrictions else opts[P]
        return min(sum(W.get((P,Q),0) for Q in a[1]) for a in choices)
    for Q,k in incoming.items():assert k<=2+spend(Q)
    total=len(forced)*2+sum(spend(P) for P in forced)
    print([(show(p),sq(opts[p][i][0])) for p,i in restrictions.items()],
          'arcs',len(W),'lower bound in half units',total)
    return total
answer=check(json.loads((here/'weights.json').read_text()),{})
print('minimum lower bound in whole decisions',(answer+1)//2)
assert answer>=1672
