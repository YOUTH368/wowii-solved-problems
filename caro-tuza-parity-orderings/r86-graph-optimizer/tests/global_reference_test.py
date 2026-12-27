"""Small independent reference check; exhaustive graph orders vs six-state DP.
Not a substitute for the Lean theorem or proof of complexity."""
from itertools import permutations
from random import Random

rng = Random(86)
def flag(a,b):
    return (0 if not a else 1 if a%2 else 2, not b)

def combine(x,y):
    a,b=x[0],y[0]
    return (b if a==0 else a if b==0 else 2 if a==b else 1, x[1] and y[1])

def penalty(f,typeB):
    return int(f[0]==2 and (not typeB or not f[1]))

def counts(adj,u,order):
    i=order.index(u)
    return sum(adj[u][v] for v in order[:i]),sum(adj[u][v] for v in order[i+1:])

def fullcost(adj,order,typeB):
    return sum(penalty(flag(*counts(adj,u,order)),typeB) for u in order)

def dp_reference(adj,cover,components,typeB):
    best=999
    for cv in permutations(cover):
        table={tuple(flag(*counts(adj,u,cv)) for u in cv):0}
        for block in components:
            row={}
            for order in permutations(cv+block):
                if tuple(v for v in order if v in cv)!=cv: continue
                c=sum(penalty(flag(*counts(adj,u,order)),typeB) for u in block)
                profile=[]
                for u in cv:
                    i=order.index(u)
                    profile.append(flag(sum(adj[u][v] for v in order[:i] if v in block),
                                        sum(adj[u][v] for v in order[i+1:] if v in block)))
                key=tuple(profile)
                row[key]=min(row.get(key,999),c)
            out={}
            for old,c in table.items():
                for new,d in row.items():
                    key=tuple(combine(x,y) for x,y in zip(old,new))
                    out[key]=min(out.get(key,999),c+d)
            table=out
            assert len(table)<=6**len(cv)
        best=min(best,min(v+sum(penalty(f,typeB) for f in s) for s,v in table.items()))
    return best

checks=0
for n in range(1,9):
    for _ in range(12 if n==8 else 24):
        k=rng.randrange(min(4,n)+1)
        cv=tuple(range(k))
        groups=[[] for _ in range(rng.randrange(1,4))]
        for v in range(k,n): groups[rng.randrange(len(groups))].append(v)
        groups=[tuple(g) for g in groups if g]
        comp={v:i for i,g in enumerate(groups) for v in g}
        adj=[[False]*n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                if i<k or j<k or comp[i]==comp[j]:
                    adj[i][j]=adj[j][i]=rng.random()<.48
        scores=[999,999]
        for order in permutations(range(n)):
            vals=[fullcost(adj,order,t) for t in (False,True)]
            scores=[min(x,y) for x,y in zip(scores,vals)]
        for t in (False,True):
            res=dp_reference(adj,cv,groups,t)
            assert scores[int(t)]==res,(n,cv,groups,t,res,scores)
            checks+=1
print(f"PASS {checks} complete direct-global vs actual component-DP A/B optimum comparisons, n=1..8")
