from pathlib import Path
from collections import Counter
from math import gcd
import contextlib,io,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
B.stats=Counter();B.cache={}
def partition(n,L):
    p=int(n**.5)
    N=sorted(a for a in L if a%p==0)
    P=[(a,a//p) for a in N]
    used={a for pair in P for a in pair}
    assert len(used)==2*len(P) and used<=set(L)
    R=set(L)-used
    assert all(gcd(n,a)==1 for a in R)
    return R,P
def two_cycles(n,a,b):
    p=int(n**.5); assert a==p*b and gcd(n,b)==1
    T=n-p;L=(p-1)//2
    C=[];D=[]
    for i in range(n):
        r,c=divmod(i,p)
        C.append((r+p*(c if not r%2 else p-1-c))*b%n)
        t,q=divmod(i,4)
        d=([2*t,2*t+1,T+2*t+1,T+2*t+2][q]) if i<4*L else 2*L+i-4*L
        D.append(d*b%n)
    out=[{B.E(u,v) for u,v in zip(X,X[1:]+X[:1])} for X in (C,D)]
    assert all(B.is_ham(n,F) for F in out)
    assert not out[0]&out[1] and out[0]|out[1]==B.orbit(n,a)|B.orbit(n,b)
    B.stats['pair_blocks']+=1
    return out
B.partition=partition;B.two_cycles=two_cycles
for p in (3,5,7,11,13,17,19):
    n=p*p;h=(n-1)//8;k=2*h
    C,keys=B.key(n,h,set(),set())
    assert set(keys[0])==set(range(1,2*k+1,2))
    assert set(keys[1])==set(range(2,2*k+1,2))
    assert B.factor_graph(n,C,keys)
    print(f"PASS p={p} n={n} k={k}, exact {2*k+1} factors")
print(dict(B.stats))
