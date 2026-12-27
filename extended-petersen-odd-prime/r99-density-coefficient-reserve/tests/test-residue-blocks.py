from math import gcd,prod
from collections import Counter
from sympy import factorint,primerange
from itertools import combinations
masks=total=rankcount=pos=0
for t in range(1,5):
 for S in combinations(list(primerange(3,20)),t):
  D=prod(S)
  residues=[i for i in range(1,D+1) if gcd(2*i-1,D)==gcd(2*i,D)==1]
  A=prod(p-1 for p in S); B=prod(p-2 for p in S)
  assert len(residues)==B
  masks+=1; total+=D
  # only one complete pair of representative blocks for large D, sample
  for mul in (1,3,9,17,81):
   n=D*mul
   if n%4!=1 or not set(factorint(mul)).issubset(S): continue
   k=(n-1)//4
   L=max(k//(8*D)-1,0)
   Q=k//D
   U={D*(Q-L+j)+i for j in range(L) for i in residues}
   assert len(U)==L*B
   assert all(7*k<8*i and 1<=i<=k and gcd(2*i-1,n)==gcd(2*i,n)==1 for i in U)
   I=0 if any(p%4==1 for p in S) else 2**len(S)
   phi=n//D*A
   if phi>=2*k+I:
    quota=min(len(U),(phi-2*k-I)//2)
    assert 2*k+2*quota+I<=phi
    pos+=quota>0
   rankcount+=len(U)
print("PASS",masks,"support masks", total,"residue positions", rankcount,"block ranks",pos,"positive quotas")
