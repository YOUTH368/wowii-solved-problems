from itertools import combinations
from functools import lru_cache
from math import comb
def sym(n,S):
    k=len(S);T=set(range(1,2*k+1))-set(S)
    H=sorted({x%n for s in S for x in (s*pow(2,-1,n),-s*pow(2,-1,n))})
    assert len(H)==2*k
    opts={d:[] for d in T}
    for i,j in combinations(range(2*k),2):
        d=min((H[j]-H[i])%n,(H[i]-H[j])%n)
        if d in T:opts[d].append((1<<i)|(1<<j))
    ds=sorted(T,key=lambda d:len(opts[d]))
    @lru_cache(None)
    def go(i,m):
        if i==k:return True
        return any(go(i+1,m|p) for p in opts[ds[i]] if not m&p)
    return go(0,0)
for k in range(2,9):
    n=4*k+1
    allS=set(combinations(range(1,2*k+1),k));ok=set()
    for S in allS:
        if sym(n,S):ok.add(S)
    either=ok|{tuple(sorted(set(range(1,2*k+1))-set(S))) for S in ok}
    print(n,len(allS),len(ok),len(either),"failure",min(allS-either,default=None),flush=True)
