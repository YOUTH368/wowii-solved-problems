from pathlib import Path
import sys,contextlib,io,random,math,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'r105-epg/public-tests'))
with contextlib.redirect_stdout(io.StringIO()):import independent_full_composite_examples as B
from direct_odd_grid import actual_pair,edges
from switch import construct
from collections import Counter
B.stats=Counter(); stats=Counter()
def two_cycles(n,a,b):
 a,b=sorted((a,b));return tuple(map(edges,actual_pair(n,a,b,True)))

def blocks(n,L):
 A=sorted(x for x in L if x%3==0); Q=sorted(x for x in L if x%(n//3)==0);U=sorted(set(L)-set(A)-set(Q))
 assert len(Q)<=1 and len(A)<=2*len(U)+len(Q)
 R=[]
 if Q:R.append((Q.pop(),A.pop() if A else U.pop()))
 for u in U:R.append((u,*[A.pop() for _ in range(min(2,len(A)))]))
 assert not A and sorted(x for b in R for x in b)==sorted(L)
 return R

def key_cycles(n,keys):
 cyc={}
 for S in blocks(n,keys):
  if len(S)==1:G=[B.orbit(n,S[0])]
  elif len(S)==2:G=two_cycles(n,*S)
  else:
   a,b,c=S; inv=pow(a,-1,n);b,c=sorted((B.folded(n,0,b*inv),B.folded(n,0,c*inv)),reverse=True)
   G=[{B.E((a*x)%n,(a*y)%n) for x,y in H} for H in construct(n,b,c)]
  for t in range(n):
   ids=[next(i for i,H in enumerate(G) if B.translate(n,{keys[x]},t)<=H) for x in S]
   if len(set(ids))==len(S):break
  else:raise AssertionError(('no alignment',n,S,keys))
  for x,i in zip(S,ids):cyc[x]=B.translate(n,G[i],-t)
  stats[len(S)]+=1
 assert set(cyc)==set(keys)
 for x,H in cyc.items():assert B.is_ham(n,H) and keys[x] in H
 assert len(set.union(*cyc.values()))==n*len(keys)
 assert set.union(*cyc.values())==set.union(*(B.orbit(n,x) for x in keys))
 return cyc
B.key_cycles=key_cycles
rng=random.Random(109)
for n in (33,57,129,177,249):
 h=(n-1)//8; first=list(range(h+1,2*h+1));second=list(range(2,h+1));seen=set()
 patterns=itertools.product((0,1),repeat=len(first)+len(second)) if h<=7 else (tuple(rng.randrange(2) for _ in first+second) for _ in range(500))
 for pat in patterns:
  F={i for i,on in zip(first,pat) if on}; S={i for i,on in zip(second,pat[len(first):]) if on}
  if not all(3*i>=4*h+1 or 3*i-3*h in S for i in F):continue
  if not all(3*i>2*h+2 for i in S):continue
  common,keys=B.key(n,h,F,S); sig=(tuple(sorted(keys[0])),tuple(sorted(keys[1])))
  if sig in seen:continue
  seen.add(sig);over=any(sum(x%3==0 for x in K)>h for K in keys)
  if not over:continue
  assert B.factor_graph(n,common,keys)
  print('PASS repaired',n,F,S,sorted(keys[0]),flush=True)
print('PASS',dict(B.stats),'blocks',dict(stats))
