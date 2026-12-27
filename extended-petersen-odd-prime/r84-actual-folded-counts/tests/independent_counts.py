"""Independent check via CRT and literal folded counts; not a Lean proof."""
from itertools import combinations
from collections import Counter
from math import prod
p=(5,7,11,13)
D=prod(p)
allS=[tuple(S) for k in range(5) for S in combinations(p,k)]
crt={S:prod(q-1 for q in p if q not in S) for S in allS}
full=Counter(tuple(q for q in p if a%q==0) for a in range(1,D+1))
assert crt==full
print('CRT support counts:',dict((k,sum(v for s,v in crt.items() if len(s)==k)) for k in range(5)))
checks=0
for t in (1,3,5,7,9,13,17,33,101):
    n=t*D
    c=Counter(tuple(q for q in p if a%q==0) for a in range(1,(n+1)//2))
    for S in allS:
        assert c[S] == (crt[S]*t-int(S==p))//2
    checks+=len(allS)
    assert sum(v for s,v in c.items() if s)==(2125*t-1)//2
    assert sum(v for s,v in c.items() if len(s)>=2)==(397*t-1)//2
    assert c[(5,7)]==60*t and c[(11,13)]==12*t
    checks+=4
    print(t, sum(v for s,v in c.items() if s), sum(v for s,v in c.items() if len(s)>=2),c[(5,7)],c[(11,13)])
print('Checks:',checks)
