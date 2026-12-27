"""Finite corroboration of the exact directed-multigraph Euler criterion.
The Lean theorem, not this test, proves the general statement.
"""
from functools import lru_cache
from itertools import combinations_with_replacement,product
from random import Random

def support_connected(n, edges, count, s):
    seen={s}
    while True:
        next_seen=seen|{v for (u,v),c in zip(edges,count) if c and u in seen}|{u for (u,v),c in zip(edges,count) if c and v in seen}
        if next_seen==seen:break
        seen=next_seen
    return all(not c or (u in seen and v in seen) for (u,v),c in zip(edges,count))

def balances(n,edges,count):
    b=[0]*n
    for (u,v),c in zip(edges,count):b[u]+=c;b[v]-=c
    return b

def witness(edges,count,s,t):
    @lru_cache(None)
    def visit(rem,u):
        if not any(rem):return () if u==t else None
        for a,(x,y) in enumerate(edges):
            if rem[a] and x==u:
                R=list(rem);R[a]-=1
                ans=visit(tuple(R),y)
                if ans is not None:return (a,)+ans
        return None
    return visit(tuple(count),s)

def check(n,edges,count,labels,costs):
    b=balances(n,edges,count)
    tested=0
    for s,t in product(range(n),repeat=2):
        ok=b==[int(v==s)-int(v==t) for v in range(n)] and support_connected(n,edges,count,s)
        path=witness(edges,count,s,t)
        assert (path is not None)==ok,(n,edges,count,s,t)
        if path is not None:
            assert tuple(path.count(e) for e in range(len(edges)))==tuple(count)
            assert sum(costs[e] for e in path)==sum(c*w for c,w in zip(count,costs))
            for l in set(labels):assert sum(labels[e]==l for e in path)==sum(c for c,a in zip(count,labels) if a==l)
            cursor=s
            for e in path:assert edges[e][0]==cursor;cursor=edges[e][1]
            assert cursor==t
        tested+=1
    return tested

def main():
    n=3;edges=list(product(range(n),repeat=2));labels=[(u+v)%3 for u,v in edges];costs=[(2*u+v)%4 for u,v in edges]
    checks=0
    for m in range(6):
        for multiset in combinations_with_replacement(range(len(edges)),m):
            counts=tuple(multiset.count(e) for e in range(len(edges)))
            checks+=check(n,edges,counts,labels,costs)
    baseline=checks;rng=Random(87317)
    for _ in range(200):
        n=rng.randrange(1,6)
        # Multiple distinct edge types may share identical endpoints.
        edges=[(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(1,9))]
        counts=[rng.randrange(3) for e in edges]
        labels=[rng.randrange(4) for e in edges]
        costs=[rng.randrange(5) for e in edges]
        checks+=check(n,edges,counts,labels,costs)
    print(f"PASS {checks} exact source-target criterion/witness tests ({baseline} exhaustive on 3 vertices ≤5 arcs; {checks-baseline} randomized, loops/parallel edge types, label counts and weighted cost).")

if __name__=="__main__":main()
