from functools import lru_cache
from itertools import product

def solve(bits,typ):
 n=len(bits); adj=[sum(1<<j for j in range(n) if i!=j and bits[max(i,j)]) for i in range(n)]
 @lru_cache(None)
 def f(S):
  if not S:return (0,())
  best=(n+1,())
  for i in range(n):
   if not S>>i&1: continue
   d=(adj[i]&S).bit_count()
   out=(adj[i]&~S).bit_count()
   bad= (d>0 and d%2==0 and (typ=='A' or out>0))
   a,v=f(S^(1<<i)); cand=(a+bad,(i,)+v)
   if cand<best:best=cand
  return best
 @lru_cache(None)
 def extreme(S):
  if not S:return 0
  ix=[i for i in range(n) if S>>i&1]
  opts=[]
  for i in {ix[0],ix[-1]}:
   d=(adj[i]&S).bit_count();out=(adj[i]&~S).bit_count();bad= (d>0 and d%2==0 and (typ=='A' or out>0))
   opts.append(bad+extreme(S^(1<<i)))
  return min(opts)
 return f((1<<n)-1),extreme((1<<n)-1)
for t in 'AB':
 for n in range(2,12):
  for b in product((0,1),repeat=n-1):
   a,e=solve((0,)+b,t)
   if a[0]<e: print('counterexample',t,n,b,a,e,flush=True);break
  else: print('all pass',t,n,flush=True);continue
  break
