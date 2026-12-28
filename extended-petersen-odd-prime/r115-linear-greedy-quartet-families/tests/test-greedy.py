from random import Random
from itertools import product
rng=Random(115)
# Independently construct residual edges from direction inventory,
# rather than copy the Lean coreLower formula.
def make(h,m,C):
 k=2*h;n=4*k+1;K=k-2*m
 residual=sorted(set(range(1,2*k+1))-set(range(2,4*m+2))-{1,K})
 assert len(residual)==2*(K-1)
 P=[]
 for j,(a,b) in enumerate(zip(residual[::2],residual[1::2])):
  assert b==a+1
  P.extend((j,(j-a)%n))
 P += [K-1,K]
 components=[P]
 used=set(P)
 attempts=0
 expected=[]
 for i,z in enumerate(C):
  a=4*i+2
  # Compute all elementary length quartets by searching a small formula set:
  # signed length order a,a+2,-(a+1),-(a+3), etc.
  lengths=[[a,-a-2,-a-1,a+3],[a,-a-1,-a-2,a+3],
           [a,-a-1,a+3,-a-2]][z%3]
  assert sum(lengths)==0
  Q=[0]
  for d in lengths[:3]: Q.append(Q[-1]+d)
  Q=[x-min(Q) for x in Q]
  # Independent exhaustive admissible-translation scan, choosing last feasible
  # for adversarial high placements rather than first.
  cand=[t for t in range(K+1,K+2+16*i) if not any(t+x in used for x in Q)]
  assert cand
  t=cand[-1] if i%2 else cand[0]
  Q=[t+x for x in Q]
  assert K<min(Q) and max(Q)<K+2*k
  assert not (set(Q)&used);used.update(Q)
  if z>=3: Q=Q[1:]+Q[:1]
  components.append(Q)
  # independent upper span bound 2a+3
  assert max(Q)<=t+2*a+3
  expected.append(frozenset(abs(lengths[j]) for j in range(z//3,4,2)))
 vertices=sum(components,[])
 assert len(vertices)==2*k and len(set(vertices))==2*k
 assert min(vertices)>=0 and max(vertices)<n
 D=[set(),set()]
 for Q in components:
  for j,(u,v) in enumerate(zip(Q,Q[1:]+Q[:1])):
   d=min((u-v)%n,(v-u)%n)
   assert d not in D[0] and d not in D[1] and 1<=d<=2*k
   D[j%2].add(d)
 assert D[0]|D[1]==set(range(1,2*k+1))
 # each coordinate can be decoded uniquely from left lengths
 for i,e in enumerate(expected): assert D[0]&set(range(4*i+2,4*i+6))==e
 return frozenset(D[0]),components

count=edges=0
for m in range(1,41):
 h0=max(3*m+1,6*m-3)
 for h in (h0,h0+1,h0+11):
  masks=list(product(range(6),repeat=m)) if m<=3 else [tuple(rng.randrange(6) for _ in range(m)) for _ in range(5)]
  answers={}
  for C in masks:
   S,_=make(h,m,C);assert answers.setdefault(S,C)==C
   count+=1;edges+=4*h
  if m>3:
   C=[0]*m;S0,_=make(h,m,C)
   # Each individual coordinate independently varies.
   for i in range(m):
    C[i]=1+rng.randrange(5)
    S,_=make(h,m,C);assert S!=S0
    count+=1;edges+=4*h;C[i]=0
print('PASS greedy linear boundary keys:',count,'edges',edges,flush=True)
# Full graph factorization via separately checked semiprime construction.
import ast,sys
from pathlib import Path
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'r109-obstruction'))
source=ast.parse((R/'r109-obstruction/repair-semiprime.py').read_text())
source.body=source.body[:next(i for i,x in enumerate(source.body) if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='rng' for t in x.targets))]
exec(compile(source,'repair-semiprime','exec'))
B.stats.clear();stats.clear()
for q in (11,19,43,59,67,83,107,131):
 n=3*q;h=(n-1)//8
 if 8*h+1!=n:continue
 m=min((h-1)//3,(h+3)//6)
 if not m:continue
 masks=list(product(range(6),repeat=m)) if m<=2 else [tuple(rng.randrange(6) for _ in range(m)) for _ in range(10)]
 seen=set()
 for C in masks:
  S,components=make(h,m,C);seen.add(S)
  common=set(sum(components,[]));keys=[{},{}]
  for V in components:
   for j,(u,v) in enumerate(zip(V,V[1:]+V[:1])):
    keys[j%2][min((v-u)%n,(u-v)%n)]=B.E(u,v)
  assert B.factor_graph(n,common,keys)
 print('PASS full semiprime n',n,'h',h,'m',m,'literal sets',len(seen),flush=True)
print('TOTAL graph factors',dict(B.stats),'block counts',dict(stats),flush=True)
