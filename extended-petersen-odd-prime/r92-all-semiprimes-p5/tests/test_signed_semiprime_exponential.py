from pathlib import Path
from collections import Counter
from math import gcd
import contextlib,io,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'r88-divisor-hamilton-construction'/'tests'))
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
B.stats=Counter()
p=q=None
def partner(n,a):
    if a%p==0:
        A,M,v=p,q,a//p
        b=v if v%p else 2*q-v
        assert b<2*q
    else:
        assert a%q==0
        A,M,v=q,p,a//q
        b=v+2*p*(q//4-1)
        if b%q==0:b=v+2*p*(q//4-2)
        assert b>2*q
    assert 1<=b<=n//2 and gcd(b,n)==1 and a%2==b%2 and ((A*b-a)%n==0 or (A*b+a)%n==0)
    assert n==A*M
    return A,M,b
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
    T=A*(M-1);L=(A-1)//2
    C=[];D=[]
    for i in range(n):
        r,c=divmod(i,M)
        C.append((r+A*(c if not r%2 else M-1-c))*b%n)
        j,s=divmod(i,4)
        d=([2*j,2*j+1,T+2*j+1,T+2*j+2][s]) if i<4*L else 2*L+i-4*L
        D.append(d*b%n)
    out=[{B.E(u,v) for u,v in zip(X,X[1:]+X[:1])} for X in (C,D)]
    assert all(B.is_ham(n,F) for F in out)
    assert not out[0]&out[1] and out[0]|out[1]==B.orbit(n,a)|B.orbit(n,b)
    B.stats['pair_blocks']+=1
    return out
B.partition=partition;B.two_cycles=two_cycles
def oddkey(n,k,sw):
    isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
    f=[]
    for t in range(2*k):
        if isA:
            if t==2*k-1:w=k+2*r-2
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j if j<r else j+1;w=j-1+2*i if i in sw else n+j-2*i
        else:
            if t==2*k-3:w=k-1
            elif t==2*k-2:w=k+1
            elif t==2*k-1:w=k+2*r
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j+1 if j+1<r else j+2;w=j-1+2*i if i in sw else n+j-2*i
        f.append(w%n)
    assert len(set(f))==2*k
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    return set(f),keys

def admissible(k,i):
    if k%2==0:
        h=k//2
        return h<i<=2*h and 4*h+1<=3*i
    isA=k%4==3
    r=3*(k+1)//4 if isA else (3*k+1)//4
    rank=(i if i<r else i-1) if isA else (i-1 if i<r else i-2)
    special=k+2*r-2 if isA else k+2*r
    return (1 if isA else 2)<=i<=k and i!=r and k+5<=3*i and rank-1+2*i!=special
def safe(p,q,k,i):
    return (admissible(k,i) and (2*i-1)%p and (2*i)%p and (2*i-1)%q and (2*i)%q
        and 4*q<2*(2*i-1) and 2*(2*i)<p*(q-11))

for p,q in [(5,61),(5,73),(5,229),(5,233),(5,241),(7,211),(11,211)]:
    n=p*q;k=(n-1)//4
    assert n==4*k+1
    if q>=200:
        U={p*(11*q//50+j)+r for j in range(q//200) for r in range(1,p//2+1)
          if (2*(p*(11*q//50+j)+r)-1)%q and (2*(p*(11*q//50+j)+r))%q}
        assert len(U)>=(q//200)*(p//2-1)
        assert all(safe(p,q,k,i) for i in U)
    else:
        U={i for i in range(1,k+1) if safe(p,q,k,i)}
    assert U
    for sw in [U,{i for i in U if i%2==0}]:
        C,keys=B.key(n,k//2,sw,set()) if k%2==0 else oddkey(n,k,sw)
        assert set(keys[0])=={2*i if i in sw else 2*i-1 for i in range(1,k+1)}
        assert set(keys[1])=={2*i-1 if i in sw else 2*i for i in range(1,k+1)}
        if n<1300:
            assert B.factor_graph(n,C,keys)
            print(f"PASS full signed semiprime graph p={p} q={q} n={n}, swaps={len(sw)}, factors={2*k+1}")
        else:
            for L in keys:partition(n,L)
            print(f"PASS signed key + matching (not full graph) p={p} q={q} n={n}, swaps={len(sw)}")
print(dict(B.stats))
