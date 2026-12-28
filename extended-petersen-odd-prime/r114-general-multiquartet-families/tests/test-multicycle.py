from math import isqrt
from itertools import product
from random import Random
rng=Random(113)
def cycles(k,m,choices):
 n=4*k+1;K=k-2*m
 assert k%2==0 and k>=6*m+2 and 4*m*(m+1)<=2*k-1
 assert len(choices)==m
 C=[];T=[]
 for j in range(K):
  if j==K-1:C.extend([j,K])
  else:
   l=2*j+4*m+(2 if j < K//2-2*m-1 else 3)
   C.extend([j,n+j-l])
 T.append(C)
 for i,c in enumerate(choices):
  a=4*i+2;d=a+3
  V=([d,d+a,a+1,0],[d,d+a,a+2,0],[1,a+1,0,d])[c%3]
  if c>=3:V=V[1:]+V[:1]
  x=K+1+4*i*(i+1)
  T.append([x+y for y in V])
 allV=sum(T,[]);assert len(allV)==2*k and len(set(allV))==2*k and all(0<=v<n for v in allV)
 L=[[],[]]
 for C in T:
  for j,(x,y) in enumerate(zip(C,C[1:]+C[:1])):
   L[j%2].append(min((y-x)%n,(x-y)%n))
 assert sorted(L[0]+L[1])==list(range(1,2*k+1))
 for c,i in zip(choices,range(m)):
  Q=set(range(4*i+2,4*i+6))
  assert len(Q&set(L[0]))==2
 return frozenset(L[0])
num=edges=0
for h in range(4,201):
 k=2*h
 for m in range(1,k//6+1):
  if k<6*m+2 or 4*m*(m+1)>2*k-1:break
  masks=list(product(range(6),repeat=m)) if m<=2 else [tuple(rng.randrange(6) for _ in range(m)) for _ in range(25)]
  seen={}
  for c in masks:
   S=cycles(k,m,c)
   assert seen.setdefault(S,c)==c
   num+=1;edges+=2*k
print(f'PASS {num} structured multicycle keys, {edges} verified actual edges; all 6^m masks for m<=2, sampled larger m')
print('n=33,k=8,m=1 literal sets:')
for c in range(6): print(c,sorted(cycles(8,1,(c,))))
