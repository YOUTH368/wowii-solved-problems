from pathlib import Path
from collections import Counter
from math import gcd
import contextlib,io,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'r88-divisor-hamilton-construction'/'tests'))
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as E
E.stats=Counter()
p=q=None
def partner(a):
    if a%p==0:
        v=a//p;b=2*q-v if v%p==0 else v;A=p;M=q
        assert 2*b<4*q
    else:
        assert a%q==0;w=a//q;b=w+2*p*(q//4-1)
        if b%q==0:b=w+2*p*(q//4-2)
        if (p,q,a)==(5,13,13):b=11
        A=q;M=p
        # high band not required for finite certificates
    assert 1<=b<(p*q)/2 and gcd(p*q,b)==1 and a%2==b%2 and (A*b%(p*q)==a or A*b%(p*q)==p*q-a)
    return b,A,M
def partition(n,L):
    P=[(a,partner(a)[0]) for a in L if gcd(n,a)>1]
    U={a for pair in P for a in pair}
    assert len(U)==2*len(P) and U<=set(L)
    R=set(L)-U
    assert all(gcd(n,a)==1 for a in R)
    return R,P
def two_cycles(n,a,b):
    b0,A,M=partner(a);assert b==b0
    T=A*(M-1);L=(A-1)//2
    C=[];D=[]
    for i in range(n):
        r,c=divmod(i,M)
        C.append((r+A*(c if not r%2 else M-1-c))*b%n)
        t,s=divmod(i,4)
        d=([2*t,2*t+1,T+2*t+1,T+2*t+2][s]) if i<4*L else 2*L+i-4*L
        D.append(d*b%n)
    out=[{E.E(u,v) for u,v in zip(X,X[1:]+X[:1])} for X in (C,D)]
    assert all(E.is_ham(n,F) for F in out)
    assert not out[0]&out[1] and out[0]|out[1]==E.orbit(n,a)|E.orbit(n,b)
    E.stats['pair_blocks']+=1
    return out
E.partition=partition;E.two_cycles=two_cycles
def oddkey(n,k):
    isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
    f=[]
    for q0 in range(2*k):
        if isA:
            if q0==2*k-1:w=k+2*r-2
            elif q0%2==0:w=q0//2
            else:j=(q0+1)//2;i=j if j<r else j+1;w=n+j-2*i
        else:
            if q0==2*k-3:w=k-1
            elif q0==2*k-2:w=k+1
            elif q0==2*k-1:w=k+2*r
            elif q0%2==0:w=q0//2
            else:j=(q0+1)//2;i=j+1 if j+1<r else j+2;w=n+j-2*i
        f.append(w%n)
    assert len(set(f))==2*k
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):keys[i%2][E.folded(n,u,v)]=E.E(u,v)
    return set(f),keys
for p,q in [(5,13),(5,17),(5,29),(5,37),(5,41),(5,53),(7,11),(7,19),(7,23)]:
 n=p*q;k=(n-1)//4
 assert n%4==1
 C,keys=E.key(n,k//2,set(),set()) if k%2==0 else oddkey(n,k)
 assert set(keys[0])==set(range(1,2*k+1,2))
 assert set(keys[1])==set(range(2,2*k+1,2))
 assert E.factor_graph(n,C,keys)
 print(f"PASS p={p},q={q},n={n},k={k}, {2*k+1} exact factors")
print(dict(E.stats))
