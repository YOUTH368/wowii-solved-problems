from math import gcd
from itertools import combinations
from random import Random

def edge(n,x,y): return tuple(sorted((x%n,y%n)))
def orbit(n,d): return {edge(n,x,x+d) for x in range(n)}
def cycles(n,E):
    adj=[[] for _ in range(n)]
    for x,y in E:
        adj[x].append(y); adj[y].append(x)
    assert all(len(a)==2 for a in adj)
    remaining=set(range(n)); cc=[]
    while remaining:
        x=next(iter(remaining)); seen={x}; p=x
        while True:
            y=next((y for y in adj[p] if y not in seen),None)
            if y is None:break
            seen.add(y); p=y
        assert x in adj[p]
        remaining-=seen; cc.append(len(seen))
    return sorted(cc)
def construction(n,B,C,t=0):
    E=[orbit(n,1),orbit(n,B),orbit(n,C)]
    original=[e.copy() for e in E]
    for j,D,x in [(1,B,t),(1,B,t+B+1),(2,C,t+1),(2,C,t+B+2)]:
        aa={edge(n,x,x+1),edge(n,x+D,x+D+1)}
        bb={edge(n,x,x+D),edge(n,x+1,x+D+1)}
        assert len(aa)==len(bb)==2
        assert aa<=E[0] and bb<=E[j]
        E[0]=(E[0]-aa)|bb
        E[j]=(E[j]-bb)|aa
        assert cycles(n,E[0])==[n]
    assert all(cycles(n,e)==[n] for e in E)
    assert set.union(*E)==set.union(*original) and sum(map(len,E))==3*n
    return E,original

def check(n,B,C,rand,keys=8):
    E,O=construction(n,B,C)
    starts=[{x for x in range(n) if edge(n,x,x+d) not in E[j]} for j,d in enumerate((1,B,C))]
    assert list(map(len,starts))==[8,4,4]
    for _ in range(keys):
        a=[rand.randrange(n) for _ in E]
        forbidden={(a[j]-x)%n for j in range(3) for x in starts[j]}
        assert len(forbidden)<=16
        t=next(t for t in range(n) if t not in forbidden)
        F,_=construction(n,B,C,t)
        assert all(edge(n,a[j],a[j]+d) in F[j] for j,d in enumerate((1,B,C)))
    return keys

rng=Random(109)
instances=keys=0
for n in range(21,250,12):
    D=[d for d in range(3,n//2+1,3) if gcd(n,d)==3]
    for C,B in combinations(D,2):
        keys+=check(n,B,C,rng,3)
        instances+=1
for n in [261,501,1005,2001,5001]:
    D=[d for d in range(3,n//2+1,3) if gcd(n,d)==3]
    for _ in range(10):
        C,B=sorted(rng.sample(D,2))
        keys+=check(n,B,C,rng,2); instances+=1
print(f'PASS {instances} normalized triples, {keys} arbitrary-key translations. Four switch cycle check after each switch; exact full cover.')
