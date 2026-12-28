from itertools import combinations
from random import Random
from math import gcd
rng=Random(111)
tests=edges=0
for h in range(2,501):
 k=2*h;n=4*k+1
 U=list(range((k+2)//3,k-1))
 masks=[set(),set(U)]+([{j for j in U if rng.randrange(2)} for _ in range(30)] if len(U)>8 else [{U[i] for i in range(len(U)) if bits>>i&1} for bits in range(1<<len(U))])
 sets={}
 for T in masks:
  V=[];L=[]
  for j in range(k):
   if j==k-1: V += [j,k]; L += [1,k]
   else:
    l=2*j+2 if j<h-1 else 2*j+3
    V += [j,j+l+1 if j in T else n+j-l]
    L += [l+1,l] if j in T else [l,l+1]
  assert len(set(V))==2*k and min(V)>=0 and max(V)<n
  assert [min((x-y)%n,(y-x)%n) for x,y in zip(V,V[1:]+V[:1])]==L
  assert set(L)==set(range(1,2*k+1))
  S=frozenset(L[::2]);assert 3 not in S
  assert sets.setdefault(S,frozenset(T))==frozenset(T)
  tests+=1; edges+=len(L)
print(f'PASS {tests} high-swap masks, {edges} exact key edges, exhaustive where free bits≤8 and randomized otherwise, all omit direction 3')
