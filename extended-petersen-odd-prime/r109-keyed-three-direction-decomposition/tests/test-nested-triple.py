from math import gcd
from itertools import combinations
def edge(x,y):return tuple(sorted((x,y)))
def orbit(n,d):return {edge(x,(x+d)%n) for x in range(n)}
def edges(C):return {edge(x,y) for x,y in zip(C,C[1:]+C[:1])}
def cycles(n,a,b):
    q=n//3
    assert 3<=b<a<n/2 and gcd(n,a)==gcd(n,b)==3
    j=(a//3)*pow(b//3,-1,q)%q
    assert 1<j<q-1
    def rowcycle(d,j,t):
        return [(t+r+d*c)%n for r,c in (
            [(0,c) for c in range(1,q+1)]
            +[(1,c) for c in range(q,j,-1)]
            +[(2,c) for c in range(j+1,j+q+1)]
            +[(1,c) for c in range(j,0,-1)])]
    red=rowcycle(a,1,0)
    blue=rowcycle(b,j,1)
    green=list(range(n))
    green[1:a+1]=reversed(green[1:a+1])
    green[a+2:2*a+2]=reversed(green[a+2:2*a+2])
    # nested blue cut at origins 1,1+b inside first interval
    green[a-b:a]=reversed(green[a-b:a])
    # second interval similarly
    green[2*a-b+1:2*a+1]=reversed(green[2*a-b+1:2*a+1])
    for C in (green,red,blue):
        assert len(C)==n and len(set(C))==n
    G,R,B=map(edges,(green,red,blue))
    assert not (G&R or G&B or R&B)
    assert G|R|B==orbit(n,1)|orbit(n,a)|orbit(n,b)
    assert len(orbit(n,1)-G)==8 and len(orbit(n,a)-R)==4 and len(orbit(n,b)-B)==4
    return G,R,B
count=0; total=0
for n in range(9,502,12):
    vals=[a for a in range(3,n//2+1,3) if gcd(n,a)==3]
    for b,a in combinations(vals,2):
        G,R,B=cycles(n,a,b)
        count+=1;total+=3*n
print(f'PASS {count} triples, {total} exact edges; maximal modulus 501')
