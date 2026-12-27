"""Independent finite examples for the BFM-key translation/coverage bridge.

The DFS constructs Hamilton decompositions only for the selected finite
instances and is not a proof of BFM in general. Translation and full
edge-cover checks use actual unordered edges.
"""
from math import gcd
from random import Random
rng=Random(948142)
def E(a,b):return tuple(sorted((a,b)))
def orbit(n,d):return {E(x,(x+d)%n) for x in range(n)}
def translate(n,H,s):return {E((a+s)%n,(b+s)%n) for a,b in H}
def is_ham(n,H):
    if len(H)!=n:return False
    adj=[set() for _ in range(n)]
    for a,b in H:
        if a==b:return False
        adj[a].add(b);adj[b].add(a)
    if any(len(v)!=2 for v in adj):return False
    seen={0}; stack=[0]
    while stack:
        for v in adj[stack.pop()]-seen:seen.add(v);stack.append(v)
    return len(seen)==n
def find(n,a,b,budget=200000):
    U=orbit(n,a)|orbit(n,b)
    adj=[set() for _ in range(n)]
    for x,y in U:adj[x].add(y);adj[y].add(x)
    full=(1<<n)-1
    path=[0]; nodes=0
    def dfs(v,visited):
        nonlocal nodes
        nodes+=1
        if nodes>budget:return None
        if visited==full:
            if 0 not in adj[v]:return None
            H={E(x,y) for x,y in zip(path,path[1:]+[0])}
            C=U-H
            return (H,C) if is_ham(n,C) else None
        choices=[w for w in adj[v] if not(visited>>w&1)]
        rng.shuffle(choices)
        choices.sort(key=lambda x:sum(not(visited>>y&1) for y in adj[x]))
        for x in choices:
            path.append(x)
            res=dfs(x,visited|1<<x)
            if res:return res
            path.pop()
            if nodes>budget:break
        return None
    ans=dfs(0,1)
    return ans,nodes
cases=[(13,1,2),(25,1,5),(25,3,10),(65,5,13),(85,5,17),(105,3,35)]
for n,a,b in cases:
    assert gcd(n,gcd(a,b))==1 and 0<a<n/2 and 0<b<n/2 and a!=b
    H,U=orbit(n,a),orbit(n,b)
    assert len(H)==len(U)==n and not H&U
    if gcd(n,a)==gcd(n,b)==1: cycles=(H,U);nodes=0
    else:cycles,nodes=find(n,a,b)
    if cycles is None:
        print('DFS budget reached (no conclusion)',n,a,b,nodes); continue
    C,D=cycles
    assert is_ham(n,C) and is_ham(n,D) and not C&D and C|D==H|U
    success=0
    for u in range(n):
      for v in range(n):
        ea,eb=E(u,(u+a)%n),E(v,(v+b)%n)
        # H1 has n odd edges, hits per orbit cannot coincide.
        ta={t for t in range(n) if E((u+t)%n,(u+a+t)%n) in C}
        tb={t for t in range(n) if E((v+t)%n,(v+b+t)%n) in C}
        assert len(ta)==len(C&H) and len(tb)==len(C&U)
        assert ta!=tb
        t=min(ta^tb)
        c,d=translate(n,C,-t),translate(n,D,-t)
        assert not c&d and c|d==H|U
        assert (ea in c)!=(eb in c)
        assert (ea in d)!=(eb in d)
        success+=1
    print('PASS',n,a,b,'DFS nodes',nodes,'orbit hits',len(C&H),len(C&U),'key origins',success)
