from math import gcd
from collections import Counter
def edge(u,v):return tuple(sorted((u,v)))
def cycle_edges(C):return {edge(x,y) for x,y in zip(C,C[1:]+C[:1])}
def three_row_cycles(q,a):
    n=3*q
    assert 0<a<n/2 and gcd(n,a)==3
    C=[0]+list(range(a,0,-1))+[a+1]+list(range(2*a+1,a+1,-1))+list(range(2*a+2,n))
    D=[(j*a)%n for j in range(1,q+1)]
    D += [(1+j*a)%n for j in [0]+list(range(q-1,1,-1))]
    D += [(2+j*a)%n for j in range(2,q+2)]
    D += [(1+a)%n]
    assert len(C)==len(D)==n and set(C)==set(D)==set(range(n))
    eC,eD=cycle_edges(C),cycle_edges(D)
    assert len(eC)==len(eD)==n and not eC&eD
    orbit=lambda d:{edge(i,(i+d)%n) for i in range(n)}
    assert eC|eD==orbit(1)|orbit(a)
    return C,D
stats=Counter()
for q in range(3,151,2):
    for a in range(3,3*q//2+1,3):
        if gcd(3*q,a)!=3:continue
        C,D=three_row_cycles(q,a)
        stats['pairs']+=1;stats['edges']+=2*3*q
print(dict(stats))
