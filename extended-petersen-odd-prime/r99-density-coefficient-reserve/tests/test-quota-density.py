import random
from math import prod
from itertools import combinations
from sympy import primerange
R=random.Random(99)
N=0; maxratio=(0,None); count=0
for j in range(1,6):
 for S in combinations(list(primerange(3,40)),j):
  D=prod(S); A=prod(p-1 for p in S); C=prod(p-2 for p in S)
  if D>=2*A: continue
  for rep in range(4):
   n=D
   while n<4*D*D+1 or n%4!=1: n*=R.choice(S)
   k=(n-1)//4; Phi=n//D*A; I=0 if any(p%4==1 for p in S) else 2**j
   base=2*k+I
   assert base<=Phi
   cap=(Phi-base)//2
   block=max(k//(8*D)-1,0)
   quota=min(cap,block*C)
   coef=min(C,8*(2*A-D))
   lb=max(n*coef//(32*D)-2*D,0)
   assert lb<=quota
   assert quota<=n*coef//(32*D)+1
   old=n//(64*D)
   if quota>old: count+=1
   rr=quota/max(old,1)
   if rr>maxratio[0]: maxratio=(rr,(S,n,quota,old))
   N+=1
print('PASS',N,'moduli;',count,'improved over R98 quota;', 'largest sampled ratio',maxratio)
