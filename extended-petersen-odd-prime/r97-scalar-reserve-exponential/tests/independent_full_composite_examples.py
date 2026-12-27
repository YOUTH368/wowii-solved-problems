"""Independent finite end-to-end composite EPG factorization examples.

Only examples: DFS is not used as a general Hamilton existence proof.
"""
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    from independent_two_orbit_test import E, orbit,translate,is_ham,find
from math import gcd
from itertools import product
from collections import Counter

def folded(n,a,b):
    d=(b-a)%n
    return min(d,n-d)

def key(n,h,first,second):
    k=2*h
    steps=[]
    for i in range(h+1,2*h+1):
        pair=[-(2*i-1),2*i]
        if i in first:pair.reverse()
        steps+=pair
    for i in range(h,1,-1):
        pair=[2*i-1,-2*(i-1)]
        if i in second:pair.reverse()
        steps+=pair
    steps.extend([1,-2*h])
    assert len(steps)==2*k
    seq=[0]
    for d in steps:seq.append((seq[-1]+d)%n)
    assert seq[-1]==0 and len(set(seq[:-1]))==2*k
    keys=[{},{}]
    for i,(a,b) in enumerate(zip(seq,seq[1:])):
        d=folded(n,a,b)
        keys[i%2][d]=E(a,b)
    assert len(keys[0])==len(keys[1])==k and set(keys[0])|set(keys[1])==set(range(1,2*k+1))
    return set(seq[:-1]),keys

def partition(n,L):
    P=[p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,int(p**0.5)+1))]
    sup={a:{p for p in P if a%p==0} for a in L}
    U=sorted(a for a in L if not sup[a]);M=sorted(a for a in L if len(sup[a])>=2)
    eps=len(L)%2
    R=U[:eps]
    V=U[eps:eps+len(M)]
    assert len(V)==len(M)
    Z=set(L)-set(R)-set(V)-set(M)
    order=sorted(Z,key=lambda x:(2*min(sup[x]) if sup[x] else 2*x+1,x))
    h=len(order)//2
    pairs=list(zip(M,V))+list(zip(order[:h],order[h:]))
    assert {x for pair in pairs for x in pair}==set(L)-set(R)
    assert all(gcd(n,gcd(a,b))==1 for a,b in pairs)
    return R,pairs

cache={}
stats=Counter()
def two_cycles(n,a,b):
    a,b=sorted((a,b))
    kk=(n,a,b)
    if kk not in cache:
        if gcd(n,a)==gcd(n,b)==1:
            cache[kk]=(orbit(n,a),orbit(n,b))
        else:
            cyc,nodes=find(n,a,b,budget=1000000)
            if cyc is None:return None
            cache[kk]=cyc
        stats['pair_blocks']+=1
    C,D=cache[kk]
    assert is_ham(n,C) and is_ham(n,D) and not C&D and C|D==orbit(n,a)|orbit(n,b)
    return C,D

def key_cycles(n,keys):
    L=list(keys)
    R,pairs=partition(n,L)
    cycles={r:orbit(n,r) for r in R}
    for a,b in pairs:
        ans=two_cycles(n,a,b)
        if ans is None:return None
        C,D=ans
        ea,eb=keys[a],keys[b]
        t=next(t for t in range(n) if (translate(n,{ea},t).issubset(C)) != (translate(n,{eb},t).issubset(C)))
        c,d=translate(n,C,-t),translate(n,D,-t)
        if ea in c:cycles[a],cycles[b]=c,d
        else:cycles[a],cycles[b]=d,c
    agg=[]
    for x,c in cycles.items():
        assert is_ham(n,c) and keys[x] in c
        agg+=list(c)
    assert len(agg)==len(set(agg)) and set(agg)==set().union(*(orbit(n,x) for x in L))
    return cycles

def split(n,C,e):
    u,v=e
    adj=[set() for _ in range(n)]
    for a,b in C-{e}:adj[a].add(b);adj[b].add(a)
    path=[u];prev=None;cur=u
    while cur!=v:
        nxt=next(x for x in adj[cur] if x!=prev)
        path.append(nxt);prev,cur=cur,nxt
    assert len(path)==n and len(set(path))==n
    edges=[E(a,b) for a,b in zip(path,path[1:])]
    return {v:set(edges[::2]),u:set(edges[1::2])}

def factor_graph(n,common,keys):
    F0={E((0,a),(0,b)) for a,b in keys[0].values()}|{E((1,a),(1,b)) for a,b in keys[1].values()}|{E((0,v),(1,v)) for v in range(n) if v not in common}
    near=[]
    for side in (0,1):
        cyc=key_cycles(n,keys[side])
        if cyc is None:return False
        N={}
        for l,c in cyc.items():
            for v,M in split(n,c,keys[side][l]).items():
                assert v not in N
                N[v]={E((side,a),(side,b)) for a,b in M}
        assert set(N)==common
        near.append(N)
    factors=[F0]+[near[0][v]|near[1][v]|{E((0,v),(1,v))} for v in sorted(common)]
    k=len(keys[0]);allV={(b,x) for b in (0,1) for x in range(n)}
    allE={E((0,v),(1,v)) for v in range(n)}
    for b in (0,1):
        for l in keys[b]:allE|={E((b,u),(b,v)) for u,v in orbit(n,l)}
    for F in factors:
        assert len(F)==n
        vs=[v for e in F for v in e]
        assert len(set(vs))==2*n and set(vs)==allV
    agg=[e for F in factors for e in F]
    assert len(agg)==len(set(agg)) or len(agg)==0
    assert set(agg)==allE and len(factors)==2*k+1
    stats['graphs']+=1;stats['factors']+=len(factors);stats['edges']+=len(agg)
    return True

# n=25, k=6, h=3; all allowable dependent patterns (including ordinary
# independent subfamily) checked. Nonunit lengths 5,10 cannot be treated as Hamilton alone.
n=25;h=3
for ff in product((False,True),repeat=h):
  first={i+h+1 for i,on in enumerate(ff) if on}
  for ss in product((False,True),repeat=h-1):
    second={i+2 for i,on in enumerate(ss) if on}
    if not all(3*i>=4*h+1 or (3*i-3*h in second) for i in first):continue
    if not all(3*i>2*h+2 for i in second):continue
    common,keys=key(n,h,first,second)
    ok=factor_graph(n,common,keys)
    print('PASS' if ok else 'DFS budget reached (no conclusion)',n,sorted(first),sorted(second),sorted(keys[0]))
print(dict(stats))
