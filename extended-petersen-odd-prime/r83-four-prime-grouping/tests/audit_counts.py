from collections import Counter
from itertools import combinations
from random import Random
from fractions import Fraction as Q
from math import gcd
rng=Random(74392)
P=(5,7,11,13)
assert sum(Q(1,p) for p in (5,7,11,17))<Q(1,2)
assert Q(1,5)+Q(1,77)+Q(1,91)+Q(1,143)<Q(1,4)
assert Q(1,7)+Q(1,35)+Q(1,55)+Q(1,77)<Q(1,4)
# Support counts only, independent from author's direct pairing implementation.
def S(a,p):return sum(1<<i for i,q in enumerate(p) if a%q==0)
def counts(n,p):
 k=(n-1)//4
 return Counter(S(a,p) for a in range(1,2*k+1))
def check(c,n,p):
 k=(n-1)//4; eps=k%2
 assert sum(c.values())==k
 U=c[0];M=sum(v for s,v in c.items() if s.bit_count()>=2)
 D=M-U+eps
 assert U>=eps
 r=max(0,(D+1)//2)
 if r:
  assert p==P and c[3]>=r and c[12]>=r
 # count distinct supports and parity, without constructing author algorithm
 assert 0<=M-2*r<=U-eps
 R=k-2*(M-r)-eps
 assert R>=0 and R%2==0
 assert all(2*c[1<<i]<=R for i in range(len(p)))
 return D
mods=[(5,(5,)),(25,(5,)),(49,(7,)),(125,(5,)),(385,(5,7,11)),(1225,(5,7)),(5005,P),(25025,P),(5005*49,P),(5005*121,P),(6545,(5,7,11,17)),(8645,(5,7,13,19))]
total=0
for n,p in mods:
 if n%4!=1: continue
 c=counts(n,p);k=(n-1)//4
 if p==P:
  t=n//5005
  assert sum(v for s,v in c.items() if s==0)==1440*t
  assert sum(v for s,v in c.items() if s.bit_count()>0)==(2125*t-1)//2
  assert sum(v for s,v in c.items() if s.bit_count()>1)==(397*t-1)//2
  assert c[3]==60*t and c[12]==12*t
 # Construct worst-case class fills, missing A or B first, maximize p classes, minimize units.
 orders=[sorted(c,key=lambda s:s.bit_count(),reverse=True)]
 for s in c:
  orders.extend([sorted(c,key=lambda q:(q==s,q.bit_count()),reverse=True),
                 sorted(c,key=lambda q:(q!=s,q.bit_count()),reverse=True)])
 for _ in range(300): orders.append(rng.sample(list(c),len(c)))
 ds=[]
 for order in orders:
  X=Counter();need=k
  for s in order:
   take=min(need,c[s]);X[s]=take;need-=take
  assert need==0
  ds.append(check(X,n,p));total+=1
 print(n,'classes',len(c),'orders',len(orders),'Dmax observed',max(ds))
print('Independent support-count checks:',total)
