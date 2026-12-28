from math import gcd
from itertools import combinations,product
from collections import Counter

def edge(n,a,b):return tuple(sorted((a%n,b%n)))
def cycles(n,ds):return [{edge(n,v,v+d) for v in range(n)} for d in ds]
def sw(n,G,i,d,x):
 A={edge(n,x,x+1),edge(n,x+d,x+d+1)}; B={edge(n,x,x+d),edge(n,x+1,x+1+d)}
 assert A<=G[0] and B<=G[i],(n,d,x,A-G[0],B-G[i]);G[0]=(G[0]-A)|B;G[i]=(G[i]-B)|A

def validate(n,ds,G):
 E=set.union(*cycles(n,ds)); assert sum(map(len,G))==len(E) and set.union(*G)==E
 for C in G:
  adj=[[] for _ in range(n)]
  for a,b in C:adj[a].append(b);adj[b].append(a)
  assert all(len(t)==2 for t in adj)
  seen={0}; q=[0]
  for u in q:
   for v in adj[u]:
    if v not in seen:seen.add(v);q.append(v)
  assert len(seen)==n

def construct(n,B,C):
 G=cycles(n,[1,B,C]);
 for i,d,x in [(1,B,0),(1,B,B+1),(2,C,1),(2,C,B+2)]:sw(n,G,i,d,x)
 validate(n,[1,B,C],G)
 return G

def offsets(n,ds,G,exhaust=True):
 bad=[{v for v in range(n) if edge(n,v,v+d) not in G[i]} for i,d in enumerate(ds)]
 if sum(map(len,bad))<n:
  # test each origin tuple directly if requested, modulo translation fix first origin 0
  if exhaust:
   full=(1<<n)-1; masks=[sum(1<<v for v in b) for b in bad]
   rot=lambda m,x:(m>>x)|((m&((1<<x)-1))<<(n-x))
   assert all((masks[0]|rot(masks[1],x)|rot(masks[2],y))!=full for x,y in product(range(n),repeat=2))
  return True
 return False
if __name__=='__main__':
 stats=Counter()
 for n in range(21,202,6):
  D=[x for x in range(1,(n+1)//2) if gcd(n,x)==3]
  for C,B in combinations(D,2):
   try:G=construct(n,B,C)
   except AssertionError as e:print('FAIL',n,B,C,e);raise
   assert offsets(n,[1,B,C],G,n<=63)
   stats['decompositions']+=1;stats['edges']+=3*n
   if n<=63:stats['origin-triples up to translation']+=n*n
 print('PASS',dict(stats))
