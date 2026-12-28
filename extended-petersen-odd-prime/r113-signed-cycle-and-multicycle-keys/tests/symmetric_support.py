from itertools import combinations
from functools import lru_cache
from math import gcd
from collections import Counter
import json,sys,time

def fold(n,d):d%=n;return min(d,n-d)
def support(n,S):
 inv2=pow(2,-1,n)
 return sorted({sgn*s*inv2%n for s in S for sgn in (1,-1)})
def solve(n,S,connected=False):
 k=len(S);H=support(n,S);assert len(H)==2*k
 T=sorted(set(range(1,2*k+1))-set(S));di={d:i for i,d in enumerate(T)};op=[H.index((-v)%n) for v in H]
 nbr=[[(j,1<<di[d]) for j,w in enumerate(H) if j!=i and (d:=fold(n,w-v)) in di] for i,v in enumerate(H)]
 # Optional connectivity condition checked at leaf; for exact memoization standard matching only.
 states=0
 def conn(P):
  adj={i:j for i,j in P}|{j:i for i,j in P}
  seen={0};q=[0]
  for v in q:
   for w in [op[v],adj[v]]:
    if w not in seen:seen.add(w);q.append(w)
  return len(seen)==2*k
 def dfs(V,C,P=()):
  nonlocal states;states+=1
  if not V:return P if not connected or conn(P) else None
  # pick minimum feasible vertex or direction, complete search under both.
  adj0=[]
  for i in range(2*k):
   if V>>i&1:
    opts=[(i,j,c) for j,c in nbr[i] if V>>j&1 and C&c]
    adj0.append(opts)
  for a in range(k):
   if C>>a&1:
    opts=[(i,j,c) for i in range(2*k) if V>>i&1 for j,c in nbr[i] if i<j and V>>j&1 and c==1<<a]
    adj0.append(opts)
  opts=min(adj0,key=len)
  for i,j,c in opts:
   ans=dfs(V^(1<<i)^(1<<j),C^c,P+((i,j),))
   if ans is not None:return ans
  return None
 if not connected:
  @lru_cache(None)
  def dfsm(V,C):
   nonlocal states;states+=1
   if not V:return ()
   adj0=[]
   for i in range(2*k):
    if V>>i&1:
     opts=[(i,j,c) for j,c in nbr[i] if V>>j&1 and C&c]
     adj0.append(opts)
   for a in range(k):
    if C>>a&1:
     opts=[(i,j,c) for i in range(2*k) if V>>i&1 for j,c in nbr[i] if i<j and V>>j&1 and c==1<<a]
     adj0.append(opts)
   opts=min(adj0,key=len)
   for i,j,c in opts:
    ans=dfsm(V^(1<<i)^(1<<j),C^c)
    if ans is not None:return ((i,j),)+ans
   return None
  ans=dfsm((1<<(2*k))-1,(1<<k)-1)
 else:ans=dfs((1<<(2*k))-1,(1<<k)-1)
 if ans is None:return None,states
 assert sorted(v for e in ans for v in e)==list(range(2*k));assert sorted(fold(n,H[i]-H[j]) for i,j in ans)==T
 if connected:assert conn(ans)
 return [(H[i],H[j]) for i,j in ans],states

def study(n):
 k=(n-1)//4;U=[a for a in range(1,n) if gcd(a,n)==1];seen=set(); stats=Counter();fail=[];success=[];examples={};start=time.monotonic()
 for C in combinations(range(1,2*k+1),k):
  S=frozenset(C)
  if S in seen:continue
  orb={frozenset(fold(n,u*d) for d in S) for u in U};assert not seen&orb;seen|=orb
  P,N=solve(n,S);st='match' if P else 'fail';stats[st]+=len(orb);stats['reps_'+st]+=1;stats['nodes']+=N
  if P:
   Q,M=solve(n,S,True);stats['conn' if Q else 'disc']+=len(orb);stats['reps_conn' if Q else 'reps_disc']+=1;stats['conn_nodes']+=M
   if Q:success.append((sorted(S),Q,len(orb)))
   else:examples.setdefault('disc',(sorted(S),P,len(orb)))
  else:
   fail.append((sorted(S),len(orb),N));examples.setdefault('fail',(sorted(S),len(orb),N));
  examples.setdefault(st,(sorted(S),P,len(orb)))
 assert len(seen)==sum(stats[x] for x in ('match','fail'))
 print('N',n,dict(stats),'examples',examples,'seconds',round(time.monotonic()-start,3),flush=True)
 with open(f'r113-obstruction/symmetric-{n}.json','w') as f:json.dump({'stats':dict(stats),'examples':examples,'fails':fail,'connected_reps':success},f)
 return stats
if __name__=='__main__':
 for n in (21,33):study(n)
