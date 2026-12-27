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
def snake_pair(p,v):
    n=p*p;T=p*(p-1);L=(p-1)//2
    snake=[(r+p*(c if r%2==0 else p-1-c))*v%n for r in range(p) for c in range(p)]
    other=[i*v%n for t in range(L) for i in (2*t,2*t+1,T+2*t+1,T+2*t+2)]+[i*v%n for i in range(p-1,T+1)]
    assert set(snake)==set(other)==set(range(n)) and len(snake)==len(other)==n
    C,D=cyc(snake),cyc(other)
    assert not C&D and C|D==orbit(n,p*v)|orbit(n,v)
    return C,D
def even_key(p):
    n=p*p;k=(n-1)//4;h=k//2
    steps=[]
    for i in range(h+1,2*h+1): steps += [-(2*i-1),2*i]
    for i in range(h,1,-1): steps += [2*i-1,-2*(i-1)]
    steps += [1,-2*h]
    seq=[0]
    for d in steps:seq.append((seq[-1]+d)%n)
    assert seq[-1]==0 and len(set(seq[:-1]))==2*k
    keys=[{},{}]
    for i,(a,b) in enumerate(zip(seq,seq[1:])):keys[i%2][folded(n,a,b)]=E(a,b)
    assert set(keys[0])==set(range(1,2*k+1,2)) and set(keys[1])==set(range(2,2*k+1,2))
    return set(seq[:-1]),keys
def layer(p,keys):
    n=p*p;cycles={};used=set()
    for a in keys:
        if gcd(n,a)==1:continue
        v=a//p
        assert a==p*v and gcd(n,v)==1 and v in keys and v not in used
        C,D=snake_pair(p,v)
        ea,eb=keys[a],keys[v]
        t=next(t for t in range(n) if bool(shift(n,{ea},t)&C)!=bool(shift(n,{eb},t)&C))
        C,D=shift(n,C,-t),shift(n,D,-t)
        cycles[a],cycles[v]=(C,D) if ea in C else (D,C)
        used|={a,v}
    for a in keys:
        if a not in used:
            assert gcd(n,a)==1
            cycles[a]=orbit(n,a)
    seen=set()
    for a,C in cycles.items():
        check_cycle(n,C);assert keys[a] in C and not seen&C;seen|=C
    assert seen==set().union(*(orbit(n,a) for a in keys))
    return cycles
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
total=Counter()
for p in [3,5,7,11,13,17,19,23]:
    n=p*p;k=(n-1)//4
    common,keys=even_key(p)
    near=[]
    for b in [0,1]:
        C=layer(p,keys[b]);D={}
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
    print('PASS',p,n,len(factors),len(seen),flush=True)
    total.update(graphs=1,factors=len(factors),edges=len(seen))
print(dict(total))
