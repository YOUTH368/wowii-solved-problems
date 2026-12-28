from itertools import combinations
from math import gcd
def key(k,r,s):
 n=4*k+1;p=2*r+1;q=2*s
 assert 0<=r<s<=k and (q-p==k-1 or p+q==3*k+2)
 L=[];V=[]
 for j in range(k):
  if j+1<k:
   l=2*j+1 if j<r else 2*j+2 if j<s-1 else 2*j+3
   L += [l,l+1];V += [j,n+j-l]
  else:
   V += [j,q if q-p==k-1 else n-q]
   L += [p,q]
 assert len(set(V))==2*k and all(0<=v<n for v in V)
 D=[min((x-y)%n,(y-x)%n) for x,y in zip(V,V[1:]+V[:1])]
 assert D==L and set(L)==set(range(1,2*k+1))
 return frozenset(D[::2]),V
count=edges=outside_even=0
for k in range(2,501):
 for r in range(k):
  for s in range(r+1,k+1):
   if 2*s-(2*r+1)!=k-1 and 2*r+1+2*s!=3*k+2:continue
   S,V=key(k,r,s); count+=1; edges+=2*k
   if k%2==0:
    h=k//2
    sw=lambda i: 2*i-1 not in S
    if any(sw(i) and not ((h<i<=2*h and (4*h+1<=3*i or sw(3*i-3*h))) or (2<=i<=h and 2*h+2<3*i)) for i in range(1,k+1)):
     outside_even+=1
print(f'PASS {count} explicit keys, {edges} edges, {outside_even} outside prior even dependent-choice condition')
for k in [5,8,14,17,23,26]:
 S,V=key(k,*((0,k//2) if k%2==0 else ((k+1)//2,k)))
 print(k,'S=',sorted(S),'V=',V)
