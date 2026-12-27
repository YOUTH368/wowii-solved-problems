"""Independent exact checks of assignment-price epigraph and forest candidate proof.
All integer arithmetic; no LP solver or floating point."""
import random,itertools,collections
rng=random.Random(9132026)

def optimums(cost,d):
    out={}
    for a in itertools.product(range(d),repeat=len(cost)):
        q=tuple(a.count(c) for c in range(d))
        f=sum(row[c] for row,c in zip(cost,a))
        if q not in out or f<out[q][0]:out[q]=f,a
    return out

def dual(cost,q,p):
    return sum(x*y for x,y in zip(q,p))+sum(min(x-y for x,y in zip(row,p)) for row in cost)

def shortest(cost,d,a):
    s=d; arcs=[(s,j,0) for j in range(d)]
    arcs += [(c,j,row[j]-row[c]) for row,c in zip(cost,a) for j in range(d) if j!=c]
    dist=[(0,0) if j==s else (10**30,10**30) for j in range(d+1)]
    for _ in range(d):
        new=dist[:]
        for i,j,w in arcs:
            new[j]=min(new[j],(dist[i][0]+w,dist[i][1]+1))
        dist=new
    parent=[]
    for j in range(d):
        cand=[(i,w) for i,k,w in arcs if k==j and (dist[i][0]+w,dist[i][1]+1)==dist[j]]
        assert cand
        i,w=cand[0]
        assert dist[i][1]<dist[j][1]
        parent.append((i,w))
    for i,j,w in arcs:assert dist[j][0]<=dist[i][0]+w
    p=tuple(x for x,_ in dist[:d])
    assert forest_price(parent,d)==p
    return p

def forest_price(parent,d):
    prices=[]
    for j in range(d):
        seen=set(); val=0
        while j!=d:
            if j in seen:return None
            seen.add(j); j,w=parent[j];val+=w
        prices.append(val)
    return tuple(prices)

def all_prices(cost,d):
    entering=[]
    for j in range(d):
        entering.append(set([(d,0)]+[(i,row[j]-row[i]) for i in range(d) if i!=j for row in cost]))
    return set(p for pa in itertools.product(*entering) if (p:=forest_price(pa,d)) is not None)

N=Q=F=0
for d,m,reps in [(1,0,1),(2,6,30),(3,5,35),(4,5,15),(5,4,10),(6,4,12),(6,0,1)]:
    for i in range(reps):
        cost=[[rng.randrange(-100,101) for c in range(d)] for v in range(m)]
        vals=optimums(cost,d)
        prices=all_prices(cost,d) if d<=3 else None
        N+=1
        for q,(f,a) in vals.items():
            p=shortest(cost,d,a)
            assert dual(cost,q,p)==f
            Q+=1
            if prices is not None:
                assert p in prices
                assert max(dual(cost,q,r) for r in prices)==f
                F+=1
print(f'PASS matrices={N} optimized integer quota vectors={Q} complete forest epigraph checks={F}')
