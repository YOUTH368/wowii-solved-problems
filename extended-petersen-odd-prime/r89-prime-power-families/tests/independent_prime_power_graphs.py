"""Independent finite regression of explicit valuation matching and complete EPG factorizations. Not a proof of the general theorem."""
"""Independent actual finite tests of the divisor-snake prime-square family.
Finite regression only; general theorem is in Lean."""
from collections import Counter
from math import gcd
def E(a,b): return frozenset((a,b))
def orbit(n,d): return {E(a,(a+d)%n) for a in range(n)}
def cyc(seq): return {E(a,b) for a,b in zip(seq,seq[1:]+seq[:1])}
def shift(n,Eset,t): return {E((a+t)%n,(b+t)%n) for a,b in Eset}
def folded(n,u,v): return min((v-u)%n,(u-v)%n)
def check_cycle(n,c):
    adj=[[] for _ in range(n)]
    for a,b in c: adj[a].append(b);adj[b].append(a)
    assert all(len(x)==2 for x in adj)
    seen={0};prev=-1;cur=0
    while True:
        nxt=next(x for x in adj[cur] if x!=prev)
        if nxt==0: break
        assert nxt not in seen
        seen.add(nxt);prev,cur=cur,nxt
    assert len(seen)==n
def split(n,C,e):
    u,v=e
    adj=[[] for _ in range(n)]
    for a,b in C-{e}:adj[a].append(b);adj[b].append(a)
    path=[u];prev=None;cur=u
    while cur!=v:
        nxt=next(x for x in adj[cur] if x!=prev)
        path.append(nxt);prev,cur=cur,nxt
    assert len(path)==n and len(set(path))==n
    edges=[E(a,b) for a,b in zip(path,path[1:])]
    return {v:edges[::2],u:edges[1::2]}
def key(n):
    k=(n-1)//4
    if k%2==0:
        h=k//2;steps=[]
        for i in range(h+1,2*h+1): steps += [-(2*i-1),2*i]
        for i in range(h,1,-1): steps += [2*i-1,-2*(i-1)]
        steps += [1,-2*h]
        seq=[0]
        for x in steps: seq.append((seq[-1]+x)%n)
        assert seq.pop()==0
    elif k%4==3:
        r=3*(k+1)//4
        seq=[]
        for q in range(2*k):
            j=(q+1)//2
            i=j if j<r else j+1
            seq.append(k+2*r-2 if q==2*k-1 else q//2 if q%2==0 else n+j-2*i)
    else:
        r=(3*k+1)//4
        seq=[]
        for q in range(2*k):
            j=(q+1)//2
            i=j+1 if j+1<r else j+2
            seq.append(k-1 if q==2*k-3 else k+1 if q==2*k-2 else k+2*r if q==2*k-1 else q//2 if q%2==0 else n+j-2*i)
    assert len(seq)==len(set(seq))==2*k and all(0<=a<n for a in seq)
    keys=[{},{}]
    for i,(a,b) in enumerate(zip(seq,seq[1:]+seq[:1])): keys[i%2][folded(n,a,b)]=E(a,b)
    assert set(keys[0])==set(range(1,2*k+1,2)) and set(keys[1])==set(range(2,2*k+1,2))
    return set(seq),keys

def partner(p,e,a):
    n=p**e;A=1;v=a
    while v%p==0: A*=p;v//=p
    M=n//A;b=n//p-M+v
    assert A>=p and M>=p and a==A*v and 0<2*v<M
    assert 0<b<=n//2 and gcd(n,b)==1 and b%2==a%2 and (A*b-a)%n==0
    return A,M,b

def snake_pair(n,A,M,b,a):
    T=(M-1)*A;L=(A-1)//2
    snake=[(r+A*(c if r%2==0 else M-1-c))*b%n for r in range(A) for c in range(M)]
    other=[i*b%n for t in range(L) for i in (2*t,2*t+1,T+2*t+1,T+2*t+2)]+[i*b%n for i in range(A-1,T+1)]
    assert set(snake)==set(other)==set(range(n)) and len(snake)==len(other)==n
    C,D=cyc(snake),cyc(other)
    assert not C&D and C|D==orbit(n,a)|orbit(n,b)
    return C,D

def layer(p,e,keys):
    n=p**e;cycles={};used=set()
    for a in keys:
        if gcd(n,a)==1:continue
        A,M,b=partner(p,e,a)
        assert b in keys and b not in used
        C,D=snake_pair(n,A,M,b,a)
        ea,eb=keys[a],keys[b]
        t=next(t for t in range(n) if bool(shift(n,{ea},t)&C)!=bool(shift(n,{eb},t)&C))
        C,D=shift(n,C,-t),shift(n,D,-t)
        cycles[a],cycles[b]=(C,D) if ea in C else (D,C)
        used|={a,b}
    for a in keys:
        if a not in used:
            assert gcd(n,a)==1
            cycles[a]=orbit(n,a)
    seen=set()
    for a,C in cycles.items():
        check_cycle(n,C);assert keys[a] in C and not seen&C;seen|=C
    assert seen==set().union(*(orbit(n,a) for a in keys))
    return cycles

total=Counter()
for p,e in [(3,2),(3,4),(3,6),(5,2),(5,3),(5,4),(7,2),(13,1),(37,1),(17,2)]:
    n=p**e;k=(n-1)//4
    common,keys=key(n)
    near=[]
    for b in [0,1]:
        C=layer(p,e,keys[b]);D={}
        for a,cy in C.items():
            for v,M in split(n,cy,keys[b][a]).items():
                assert v not in D
                D[v]={E((b,u),(b,w)) for u,w in M}
        assert set(D)==common
        near.append(D)
    F0={E((b,u),(b,v)) for b in [0,1] for u,v in keys[b].values()} | {E((0,v),(1,v)) for v in range(n) if v not in common}
    factors=[F0]+[near[0][v]|near[1][v]|{E((0,v),(1,v))} for v in sorted(common)]
    seen=set()
    allV={(b,v) for b in [0,1] for v in range(n)}
    for F in factors:
        assert len(F)==n and {v for e in F for v in e}==allV and not seen&F
        seen|=F
    assert len(factors)==2*k+1 and len(seen)==n*(2*k+1)
    assert seen=={E((0,v),(1,v)) for v in range(n)}|{E((b,u),(b,v)) for b in [0,1] for a in keys[b] for u,v in orbit(n,a)}
    print('PASS',p,e,n,len(factors),len(seen),flush=True)
    total.update(graphs=1,factors=len(factors),edges=len(seen))
print(dict(total))
