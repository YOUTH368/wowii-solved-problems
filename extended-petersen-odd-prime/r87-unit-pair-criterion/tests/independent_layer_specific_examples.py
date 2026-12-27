"""End-to-end actual graph tests outside global totient / ≥5-prime domain."""
from pathlib import Path
import sys,contextlib,io
sys.path.insert(0,str(Path(__file__).resolve().parent))
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
    from independent_one_unit_construction import construct
from collections import Counter
from math import gcd
B.stats=Counter();B.cache={}
def partition(n,L):
    U=sorted(a for a in L if gcd(n,a)==1)
    N=sorted(set(L)-set(U))
    k=len(L);R=U[:k%2];V=U[k%2:k%2+len(N)]
    assert len(V)==len(N)
    rest=U[k%2+len(N):]
    assert len(rest)%2==0
    h=len(rest)//2
    return R,list(zip(N,V))+list(zip(rest[:h],rest[h:]))
def two_cycles(n,a,b):
    K=(n,min(a,b),max(a,b))
    if K not in B.cache:
        B.cache[K]=construct(n,a,b);B.stats['pair_blocks']+=1
    return B.cache[K]
B.partition=partition;B.two_cycles=two_cycles
def keys_of(n,f):
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):
        keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    k=len(f)//2
    assert len(keys[0])==len(keys[1])==k and set(keys[0])|set(keys[1])==set(range(1,2*k+1))
    return set(f),keys
def check(n,f):
    common,keys=keys_of(n,f);k=len(f)//2
    phi=sum(gcd(n,x)==1 for x in range(n))
    counts=[sum(gcd(n,a)!=1 for a in side) for side in keys]
    assert phi<3*k+k%2 and all(c<=k//2 for c in counts)
    assert B.factor_graph(n,common,keys)
    print(n,'k',k,'totient',phi,'nonunits/side',counts,'lengths',list(map(sorted,keys)))
check(21,[0,18,1,17,2,12,3,4,6,13])
# k=11 odd case A no swaps, special r=9.
k=11;n=45;r=3*(k+1)//4;steps=[]
for i in range(1,k+1):
    if i!=r:steps.extend([-(2*i-1),2*i])
steps.extend([2*r-1,2*r]);f=[0]
for d in steps:f.append((f[-1]+d)%n)
assert f[-1]==0;check(n,f[:-1])
print(dict(B.stats))
