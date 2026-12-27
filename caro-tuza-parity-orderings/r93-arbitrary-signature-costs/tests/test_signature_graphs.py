"""Independent finite checks: arbitrary vertex-specific six-signature costs.
Exact physical permutation enumeration versus label-word category counts,
per-class assignment and signature convolution (not a Lenstra implementation).
"""
from itertools import permutations,product
from functools import lru_cache
from random import Random
rng=Random(9303)
cats=tuple((p,z,e) for p,z,e in product(range(2),repeat=3) if not(z and p))
idx={c:i for i,c in enumerate(cats)}
def signature(a,b):return a%2,int(a==0),int(b==0)
def add(x,y):return tuple((a^d,b&e,c&f) for (a,b,c),(d,e,f) in zip(x,y))
def raw_cost(adj,h,order):
    return sum(h[v][idx[signature(sum(adj[v][u] for u in order[:i]),sum(adj[v][u] for u in order[i+1:]))]] for i,v in enumerate(order))
def assigned_cost(items,h,quota):
    @lru_cache(None)
    def rec(q):
        if not any(q):return 0
        v=items[len(items)-sum(q)]
        return min(h[v][c]+rec(q[:c]+(q[c]-1,)+q[c+1:]) for c in range(6) if q[c])
    return rec(quota)
def local_table(adj,h,cover,comp,base):
    cls={s:[s] for s in cover}
    for v in comp:
        key=(base[v],tuple(adj[v][s] for s in cover))
        cls.setdefault(key,[]).append(v)
    labels=tuple(cls)
    ind={c:i for i,c in enumerate(labels)}
    jc=tuple(ind[s] for s in cover)
    out=set(range(len(labels)))-set(jc)
    E=[[0]*len(labels) for _ in labels]
    for i,a in enumerate(labels):
        for j,b in enumerate(labels):
            if i!=j:E[i][j]=adj[cls[a][0]][cls[b][0]]
            elif len(cls[a])>1:E[i][j]=adj[cls[a][0]][cls[a][1]]
    words=set(permutations(i for i,a in enumerate(labels) for _ in cls[a]))
    cache={}
    table={}
    for w in words:
        if tuple(a for a in w if a not in out)!=jc:continue
        q=[[0]*6 for _ in labels]
        for i,a in enumerate(w):
            if a in out:q[a][idx[signature(sum(E[a][b] for b in w[:i]),sum(E[a][b] for b in w[i+1:]))]]+=1
        prof=[]
        for a in jc:
            i=w.index(a)
            prof.append(signature(sum(E[a][b] for b in w[:i] if b in out),sum(E[a][b] for b in w[i+1:] if b in out)))
        val=0
        for a in out:
            key=(a,tuple(q[a]))
            if key not in cache:cache[key]=assigned_cost(tuple(cls[labels[a]]),h,key[1])
            val+=cache[key]
        prof=tuple(prof)
        table[prof]=min(val,table.get(prof,float("inf")))
    return table
def compressed(adj,h,S,comps,base):
    best=float("inf")
    for cover in permutations(S):
        init=tuple(signature(sum(adj[v][u] for u in cover[:i]),sum(adj[v][u] for u in cover[i+1:])) for i,v in enumerate(cover))
        dp={init:0}
        for C in comps:
            nxt={}
            row=local_table(adj,h,cover,C,base)
            for p,c in dp.items():
                for pp,cc in row.items():
                    z=add(p,pp);nxt[z]=min(c+cc,nxt.get(z,float("inf")))
            dp=nxt
        for p,c in dp.items():
            c+=sum(h[v][idx[z]] for v,z in zip(cover,p));best=min(best,c)
    return best
def make_graph(n):
    k=rng.randrange(min(2,n)+1);S=list(range(k));adj=[[0]*n for _ in range(n)]
    comps=[]; base={}; rest=list(range(k,n))
    while rest:
        m=rng.randint(1,len(rest));C,rest=rest[:m],rest[m:];comps.append(C)
        for v in C:base[v]=(len(comps),rng.randrange(min(3,m)))
        bs=sorted(set(base[v] for v in C));M={}
        for i,b in enumerate(bs):
            for c in bs[i:]:M[b,c]=M[c,b]=rng.randrange(2)
        for i,u in enumerate(C):
            for v in C[i+1:]:adj[u][v]=adj[v][u]=M[base[u],base[v]]
    for u in S:
        for v in range(u+1,n):adj[u][v]=adj[v][u]=rng.randrange(2)
    h=[[rng.randrange(0,100) if rng.random()<.85 else rng.randrange(10**14) for _ in cats] for v in range(n)]
    return adj,h,S,comps,base
cases=0
for n in range(9):
    for trial in range(20 if n<8 else 5):
        adj,h,S,comps,base=make_graph(n)
        raw=min(raw_cost(adj,h,w) for w in permutations(range(n)))
        comp=compressed(adj,h,S,comps,base)
        assert raw==comp,(n,trial,raw,comp)
        cases+=1
print("PASS",cases,"arbitrary six-signature graph optima against all physical vertex orders")
