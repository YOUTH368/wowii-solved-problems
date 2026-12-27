"""Independent CRT and exact finite interval cap corroboration."""
from itertools import combinations
from math import prod
from collections import Counter
P=(5,7,11,13)
D=prod(P)
S=[tuple(t) for i in range(5) for t in combinations(P,i)]
crt={s:prod(p-1 for p in P if p not in s) for s in S}
full={p:sum(c for s,c in crt.items() if len(s)>=2 or p in s) for p in P}
assert full==dict(zip(P,(1117,877,685,637)))
print('CRT:',full)
checks=0
for t in [1,3,5,7,9,13,17,33,101]:
    n=D*t
    counts=Counter(tuple(p for p in P if a%p==0) for a in range(1,(n+1)//2))
    for p in P:
        cap=sum(c for s,c in counts.items() if len(s)>=2 or p in s)
        assert 2*cap==full[p]*t-1
        checks+=1
        if n%4==1:
            k=(n-1)//4
            assert 2*cap<=k-1
            checks+=1
print('Checks:',checks)
