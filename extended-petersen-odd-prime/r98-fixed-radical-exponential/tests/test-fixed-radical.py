from math import prod,gcd
from itertools import combinations
from sympy import primerange
import random
r=random.Random(98)
pr=list(primerange(3,40))
tested=ranktests=0
examples=[]
for num in range(1,6):
 for S in combinations(pr,num):
  D=prod(S); A=prod(p-1 for p in S)
  if D>=2*A: continue
  for _ in range(4):
   n=D
   while n<4*max(D*D,16*D)+1 or n%4!=1:
    n*=r.choice(S)
   k=(n-1)//4; L=k//(16*D)
   I=0 if any(p%4==1 for p in S) else 2**num
   assert 2*k+2*L+I<=n//D*A
   for j in set([0,L-1]+[r.randrange(L) for _ in range(10)]) if L else []:
    i=D*(k//D-L+j)+1
    assert 1<=i<=k and 8*i>7*k and gcd(n,2*i-1)==gcd(n,2*i)==1
    ranktests+=1
   if len(examples)<10 and num>=3: examples.append((S,n,L))
   tested+=1
print("PASS",tested,"moduli",ranktests,"sampled reserve ranks",examples)
