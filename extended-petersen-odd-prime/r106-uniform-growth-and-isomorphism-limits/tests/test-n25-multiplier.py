from math import gcd
n=25;k=6
P=set(range(1,13));R={1,4,5,6,9,11};S={1,4,6,9,10,11}
def fold(x):
    x%=n
    return min(x,n-x)
def f(x):
    r=x%5;t=x//5
    return r+5*((2*t)%5)
def circ(L,x,y):return fold(y-x) in L
def graph(L,v,w):
    b,x=v;c,y=w
    return x==y if b!=c else circ(L if b==0 else P-L,x,y)
assert len(R)==len(S)==k and R<=P and S<=P
assert len({f(x) for x in range(n)})==n
assert all(circ(R,x,y)==circ(S,f(x),f(y)) for x in range(n) for y in range(n))
V=[(b,x) for b in range(2) for x in range(n)]
assert all(graph(R,(b,x),(c,y))==graph(S,(b,f(x)),(c,f(y))) for b,x in V for c,y in V)
candidates=[]
for u in range(1,n):
    if gcd(u,n)==1:
        L={fold(u*x) for x in R}
        candidates.extend([L,P-L]);assert S not in [L,P-L]
print('PASS n=25,k=6 explicit 625 circulant adjacency and 2500 EPG adjacency checks, 20 units x2 orientation candidates, no multiplier/complement equivalence. Distinct candidates',len({frozenset(T) for T in candidates}))
