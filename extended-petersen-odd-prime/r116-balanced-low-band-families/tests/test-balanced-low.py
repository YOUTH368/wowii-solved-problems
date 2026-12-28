from random import Random
from itertools import combinations
rng=Random(116)
def balanced_blocks(m,S):
 P=[(a,a+1) for a in range(2,4*m+2,2)]
 A=[p for p in P if all(a in S for a in p)]
 B=[p for p in P if all(a not in S for a in p)]
 C=[p for p in P if sum(a in S for a in p)==1]
 assert len(A)==len(B) and len(C)%2==0
 return list(zip(A,B))+list(zip(C[::2],C[1::2]))
def make(h,m,S):
 k=2*h;n=4*k+1;K=k-2*m
 assert len(S)==2*m and S<=set(range(2,4*m+2))
 residual=sorted(set(range(1,2*k+1))-set(range(2,4*m+2))-{1,K})
 P=[]
 for j,(a,b) in enumerate(zip(residual[::2],residual[1::2])):
  assert b==a+1
  P.extend((j,(j-a)%n))
 P += [K-1,K]
 components=[P];used=set(P)
 for i,((a,_),(b,_)) in enumerate(balanced_blocks(m,S)):
  D=[a,-a-1,-b,b+1]
  left=[d for d in D if abs(d) in S]
  right=[d for d in D if abs(d) not in S]
  assert len(left)==len(right)==2
  steps=[left[0],right[0],left[1],right[1]];assert sum(steps)==0
  Q=[0]
  for d in steps[:3]:Q.append(Q[-1]+d)
  Q=[x-min(Q) for x in Q]
  assert len(set(Q))==4 and max(Q)<=8*m-1
  cand=[t for t in range(K+1,K+2+16*i) if not any(t+x in used for x in Q)]
  assert cand
  t=cand[-1] if i%2 else cand[0]
  Q=[t+x for x in Q]
  assert K<min(Q) and max(Q)<K+2*k
  used.update(Q);components.append(Q)
 assert len(used)==2*k
 D=[set(),set()]
 for Q in components:
  for j,(u,v) in enumerate(zip(Q,Q[1:]+Q[:1])):
   d=min((u-v)%n,(v-u)%n)
   assert d not in D[0] and d not in D[1] and 1<=d<=2*k
   D[j%2].add(d)
 assert D[0]|D[1]==set(range(1,2*k+1))
 assert len(D[0])==len(D[1])==k
 assert D[0]&set(range(2,4*m+2))==S
 return frozenset(D[0]),components
count=edges=0
from math import comb
for m in range(1,31):
 h0=max(3*m+1,6*m-3)
 for h in (h0,h0+1,h0+7):
  L=list(range(2,4*m+2))
  S0=list(combinations(L,2*m)) if m<=3 else [tuple(sorted(rng.sample(L,2*m))) for _ in range(20)]
  answers={}
  for S in S0:
   A,_=make(h,m,set(S));assert answers.setdefault(A,S)==S
   count+=1;edges+=4*h
  if m<=3:assert len(answers)==comb(4*m,2*m)
print('PASS independent arbitrary balanced low-band family:',count,'keys',edges,'folded edges',flush=True)
# Full factors independent graph test at modest admissible semiprimes.
import ast,sys
from pathlib import Path
R=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(R/'r109-obstruction'))
source=ast.parse((R/'r109-obstruction/repair-semiprime.py').read_text())
source.body=source.body[:next(i for i,x in enumerate(source.body) if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='rng' for t in x.targets))]
exec(compile(source,'repair-semiprime','exec'))
B.stats.clear();stats.clear()
for q in (11,19,43,59,67,83):
 n=3*q;h=(n-1)//8
 if 8*h+1!=n:continue
 m=min((h-1)//3,(h+3)//6)
 if not m:continue
 L=list(range(2,4*m+2))
 masks=list(combinations(L,2*m)) if m<=1 else [tuple(sorted(rng.sample(L,2*m))) for _ in range(10)]
 seen=set()
 for S in masks:
  T,components=make(h,m,set(S));seen.add(T)
  common=set(sum(components,[]));keys=[{},{}]
  for V in components:
   for j,(u,v) in enumerate(zip(V,V[1:]+V[:1])):
    keys[j%2][min((v-u)%n,(u-v)%n)]=B.E(u,v)
  assert B.factor_graph(n,common,keys)
 print('PASS full semiprime n',n,'h',h,'m',m,'literal sets',len(seen),flush=True)
print('TOTAL graph factors',dict(B.stats),'block counts',dict(stats),flush=True)
