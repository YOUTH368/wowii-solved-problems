from pathlib import Path
from collections import Counter
from math import gcd
import contextlib,io,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'r86-epg-neutral'))
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
B.stats=Counter()
p=e=None
def val(a):
    t=0;v=a
    while v%p==0: t+=1;v//=p
    return t,v
def partition(n,L):
    N=sorted(a for a in L if a%p==0)
    P=[]
    for a in N:
        t,v=val(a);m=p**(e-t);q=p**(e-1)-m+v
        assert q in L and gcd(n,q)==1 and a%2==q%2 and (p**t*q-a)%n==0
        P.append((a,q))
    used={a for pair in P for a in pair}
    assert len(used)==2*len(P) and used<=set(L)
    R=set(L)-used;assert all(gcd(n,a)==1 for a in R)
    return R,P
def two_cycles(n,a,b):
    t,_=val(a);A=p**t;M=p**(e-t);T=A*(M-1);L=(A-1)//2
    C=[];D=[]
    for i in range(n):
        r,c=divmod(i,M)
        C.append((r+A*(c if not r%2 else M-1-c))*b%n)
        q,s=divmod(i,4)
        d=([2*q,2*q+1,T+2*q+1,T+2*q+2][s]) if i<4*L else 2*L+i-4*L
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
    for q in range(2*k):
        if isA:
            if q==2*k-1:w=k+2*r-2
            elif q%2==0:w=q//2
            else:j=(q+1)//2;i=j if j<r else j+1;w=j-1+2*i if i in sw else n+j-2*i
        else:
            if q==2*k-3:w=k-1
            elif q==2*k-2:w=k+1
            elif q==2*k-1:w=k+2*r
            elif q%2==0:w=q//2
            else:j=(q+1)//2;i=j+1 if j+1<r else j+2;w=j-1+2*i if i in sw else n+j-2*i
        f.append(w%n)
    assert len(set(f))==2*k
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    return set(f),keys

def admissible(k,i):
    isA=k%4==3
    r=3*(k+1)//4 if isA else (3*k+1)//4
    rank=(i if i<r else i-1) if isA else (i-1 if i<r else i-2)
    special=k+2*r-2 if isA else k+2*r
    return (1 if isA else 2)<=i<=k and i!=r and k+5<=3*i and rank-1+2*i!=special
def safe(p,e,k,i):
    return admissible(k,i) and (2*i-1)%p and (2*i)%p and p**(e-1)<2*i-1

for p,e in [(5,3),(37,1),(5,5),(37,3),(13,3)]:
    n=p**e;k=(n-1)//4;B0=p**(e-1)
    assert k%2==1
    if B0>=200:
        U={p*(B0//5+j)+r for j in range(B0//200) for r in range(1,p//2+1)}
        assert len(U)==(B0//200)*(p//2)
        assert all(safe(p,e,k,i) for i in U)
    else:
        U={i for i in range(1,k+1) if safe(p,e,k,i)}
    for sw in [U,{i for i in U if i%2==0}]:
        C,keys=oddkey(n,k,sw)
        assert set(keys[0])=={2*i if i in sw else 2*i-1 for i in range(1,k+1)}
        assert set(keys[1])=={2*i-1 if i in sw else 2*i for i in range(1,k+1)}
        if n<=200:
            assert B.factor_graph(n,C,keys)
            print(f"PASS full swapped graph p={p} e={e} n={n}, swaps={len(sw)}, factors={2*k+1}")
        else:
            for L in keys:partition(n,L)
            print(f"PASS swapped key + matching (not full graph) p={p} e={e} n={n}, swaps={len(sw)}")
print(dict(B.stats))
