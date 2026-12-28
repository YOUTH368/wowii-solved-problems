from itertools import combinations
from random import Random
rng=Random(112)
def calc(h,r,T):
 k=2*h;n=4*k+1;s=r+h
 V=[];L=[]
 for j in range(k):
  if j==k-1: V += [j,2*s]; L += [2*r+1,2*s]
  else:
   l=2*j+1 if j<r else 2*j+2 if j<s-1 else 2*j+3
   V += [j,j+l+1 if j in T else n+j-l]
   L += [l+1,l] if j in T else [l,l+1]
 assert len(set(V))==2*k and min(V)>=0 and max(V)<n
 assert [min((x-y)%n,(y-x)%n) for x,y in zip(V,V[1:]+V[:1])]==L
 assert set(L)==set(range(1,2*k+1))
 S=frozenset(L[::2]);assert 2*r+3 not in S
 return S
Tcount=checks=collisions=0
for h in range(2,101):
 k=2*h
 H=set(range((k+2)//3,k-1))
 allS={}
 for r in range((k-4)//3+1):
  s=r+h
  lower=lambda j:2*j+1 if j<r else 2*j+2 if j<s-1 else 2*j+3
  U=[j for j in H if j+lower(j)+1!=2*s]
  assert len(U)>=len(H)-1
  collisions+=len(H)-len(U)
  masks=[set(),set(U)]+([{j for j in U if rng.randrange(2)} for _ in range(8)] if len(U)>7 else [{U[i] for i in range(len(U)) if bits>>i&1} for bits in range(1<<len(U))])
  for T in masks:
   S=calc(h,r,T)
   assert allS.setdefault(S,(r,frozenset(T)))==(r,frozenset(T))
   Tcount+=1;checks+=2*k
print(f'PASS {Tcount} masks, {checks} actual key edges, {collisions} eligible high-rank holes, no cross-closure collision (sampled/exhaustive small)')
