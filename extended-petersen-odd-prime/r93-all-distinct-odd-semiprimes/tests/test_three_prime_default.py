from pathlib import Path
from collections import Counter
from math import gcd
import contextlib,io,sys
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
B.stats=Counter()
p=q=None
def partner(n,a):
    assert p==3
    if a%3==0:
        b=a-2
        if b==q:b=a+2
    else:
        assert a==q
        b=q-2 if q%3==1 else q-6
    assert 1<=b<=n//2 and gcd(b,n)==1 and a%2==b%2
    return gcd(n,a),n//gcd(n,a),b
def partition(n,L):
    N=sorted(a for a in L if gcd(n,a)>1)
    P=[]
    for a in N:
        A,M,b=partner(n,a)
        assert b in L
        P.append((a,b))
    used={a for pair in P for a in pair}
    assert len(used)==2*len(P) and used<=set(L)
    R=set(L)-used;assert all(gcd(n,a)==1 for a in R)
    return R,P
def two_cycles(n,a,b):
    A,M,b0=partner(n,a);assert b0==b
    d=a*pow(b,-1,n)%n
    d=min(d,n-d)
    if A==3:
        assert 0<d<n/2 and gcd(n,d)==3
        C=[0]+list(range(d,0,-1))+[d+1]+list(range(2*d+1,d+1,-1))+list(range(2*d+2,n))
        D=[(j*d)%n for j in range(1,q+1)]
        D += [(1+j*d)%n for j in [0]+list(range(q-1,1,-1))]
        D += [(2+j*d)%n for j in range(2,q+2)]
        D += [(1+d)%n]
        C=[u*b%n for u in C];D=[u*b%n for u in D]
    else:
        assert A==q and M==3 and d==q
        T=A*(M-1);L=(A-1)//2
        C=[];D=[]
        for i in range(n):
            r,c=divmod(i,M)
            C.append((r+A*(c if not r%2 else M-1-c))*b%n)
            j,s=divmod(i,4)
            z=([2*j,2*j+1,T+2*j+1,T+2*j+2][s]) if i<4*L else 2*L+i-4*L
            D.append(z*b%n)
    out=[{B.E(u,v) for u,v in zip(X,X[1:]+X[:1])} for X in (C,D)]
    assert all(B.is_ham(n,F) for F in out)
    assert not out[0]&out[1] and out[0]|out[1]==B.orbit(n,a)|B.orbit(n,b)
    B.stats['pair_blocks']+=1
    return out
B.partition=partition;B.two_cycles=two_cycles
def oddkey(n,k):
    isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
    f=[]
    for t in range(2*k):
        if isA:
            if t==2*k-1:w=k+2*r-2
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j if j<r else j+1;w=n+j-2*i
        else:
            if t==2*k-3:w=k-1
            elif t==2*k-2:w=k+1
            elif t==2*k-1:w=k+2*r
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j+1 if j+1<r else j+2;w=n+j-2*i
        f.append(w%n)
    assert len(set(f))==2*k
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    return set(f),keys
for p,q in [(3,q) for q in [11,19,23,31,43,47,59,67,71,79,83,103]]:
    n=p*q;k=(n-1)//4
    assert n==4*k+1
    C,keys=B.key(n,k//2,set(),set()) if k%2==0 else oddkey(n,k)
    assert set(keys[0])==set(range(1,2*k+1,2))
    assert set(keys[1])==set(range(2,2*k+1,2))
    assert B.factor_graph(n,C,keys)
    print(f"PASS complete semiprime factors p={p} q={q} n={n} k={k}; exact {2*k+1} factors")
print(dict(B.stats))
