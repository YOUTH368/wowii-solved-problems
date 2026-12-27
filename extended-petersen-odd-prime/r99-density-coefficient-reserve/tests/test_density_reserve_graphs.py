"""Independent actual graph tests using direct divisor and twist cycle formulas."""
from collections import Counter
from math import gcd
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
B.stats=Counter()
reserved=set()

def partition(n,L):
    N=sorted(a for a in L if gcd(n,a)>1)
    U=sorted(a for a in L if gcd(n,a)==1 and a not in reserved)
    assert len(N)<=len(U)
    return (set(L)-set(N)-set(U[:len(N)])),list(zip(N,U))

def rev(m,t):
    return [t+1-i if 1<=i<=t else i for i in range(m)]

def normalized(n,a):
    A=gcd(n,a);m=n//A;d=a//A;t=pow(d,-1,m)
    assert A>=3 and A%2==m%2==1 and 2*d<m
    if d==1:
        T=A*(m-1);L=(A-1)//2
        C=[i//m+A*(i%m if (i//m)%2==0 else m-1-i%m) for i in range(n)]
        D=[([2*(i//4),2*(i//4)+1,T+2*(i//4)+1,T+2*(i//4)+2][i%4]) if i<4*L else 2*L+i-4*L for i in range(n)]
    else:
        assert 1<t<m-1
        C,D=[],[]
        for b,old,L in [(False,rev(m,t),C),(True,[t*x%m for x in rev(m,d)],D)]:
            J={j for j in range(m) if (j>=2)==b}
            def path(j):
                cols=([0] if j==0 else list(range(1,m))) if not b else ([j] if j<m-1 else [j,0,1])
                return [((r+1)+a*c)%n for r in range(A-1) for c in (cols if r%2==0 else cols[::-1])]
            for x,y in zip(old,old[1:]+old[:1]):
                L.append(a*x%n)
                if y==(x+t)%m:
                    assert x in J
                    L+=path(x)
                elif x==(y+t)%m:
                    assert y in J
                    L+=path(y)[::-1]
                else:
                    assert (x-y)%m in [1,m-1]
    assert len(C)==len(D)==n and len(set(C))==len(set(D))==n
    return C,D

def two_cycles(n,a,b):
    assert gcd(n,a)>1 and gcd(n,b)==1
    x=a*pow(b,-1,n)%n
    d=min(x,n-x)
    C,D=normalized(n,d)
    out=[{B.E(u*b%n,v*b%n) for u,v in zip(X,X[1:]+X[:1])} for X in (C,D)]
    assert all(B.is_ham(n,F) for F in out)
    assert not out[0]&out[1] and out[0]|out[1]==B.orbit(n,a)|B.orbit(n,b)
    B.stats['pair_blocks']+=1
    return out

B.partition=partition
B.two_cycles=two_cycles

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
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):
        keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    return set(f),keys
from math import prod
import random
R=random.Random(98)
for n,D,ps in [(2025,15,[3,5])]:
    k=(n-1)//4
    assert n==4*k+1 and prod(ps)==D and k>=max(D*D,16*D,32)
    phi=sum(gcd(n,a)==1 for a in range(1,n))
    A=prod(p-1 for p in ps)
    assert phi*D==n*A and 2*A>D and phi<3*k+k%2
    Bcount=max(k//(8*D)-1,0)
    C=prod(p-2 for p in ps)
    Rset={i for i in range(1,D+1) if gcd(n,2*i-1)==gcd(n,2*i)==1}
    assert len(Rset)==C
    eligible={D*(k//D-Bcount+j)+r for j in range(Bcount) for r in Rset}
    I=0 if any(p%4==1 for p in ps) else 2**len(ps)
    L=min(Bcount*C,(phi-2*k-I)//2)
    U=set(sorted(eligible)[:L])
    assert len(eligible)==Bcount*C and len(U)==L
    assert all(1<=i<=k and 7*k<8*i and gcd(n,2*i-1)==gcd(n,2*i)==1 for i in U)
    reserved={a for i in U for a in (2*i-1,2*i)}
    assert all(2*sum(gcd(n,a)>1 for a in range(1+b,2*k+1,2))+len(U)<=k for b in (0,1))
    for sw in [U]:
        C,keys=B.key(n,k//2,sw,set()) if k%2==0 else oddkey(n,k,sw)
        want0={2*i if i in sw else 2*i-1 for i in range(1,k+1)}
        want1={2*i-1 if i in sw else 2*i for i in range(1,k+1)}
        assert set(keys[0])==want0 and set(keys[1])==want1
        assert B.factor_graph(n,C,keys)
        print(f'PASS complete-block quota n={n}, D={D}, k={k}, phi={phi}, switches={len(sw)}/{len(U)}, exact {2*k+1} factors',flush=True)
print(dict(B.stats),flush=True)
