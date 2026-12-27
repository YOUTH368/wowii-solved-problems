"""Generate hard-case square invertible odd-odd blocks and even independent.
All evidence finite; no claims beyond explicit tested instances.
"""
import random, functools
rng=random.Random(9201)
def rank(rows,p):
    xs=rows[:];r=0
    for j in range(p):
        k=next((i for i in range(r,len(xs)) if (xs[i]>>j)&1),None)
        if k is None:continue
        xs[r],xs[k]=xs[k],xs[r]
        for i in range(r+1,len(xs)):
            if (xs[i]>>j)&1:xs[i]^=xs[r]
        r+=1
    return r
def build(p,s,t):
    M=[rng.randrange(1<<p) for _ in range(p)]
    if rank(M,p)!=p:return None
    # P: A_e x B_o with even rows and nonzero columns; column parity 1+M column parity
    P=[rng.randrange(1<<p) for _ in range(s-1)]
    if any(x.bit_count()%2 for x in P):return None
    cm=0
    for x in M:cm^=x
    target=((1<<p)-1)^cm
    last=target
    for x in P:last^=x
    if last.bit_count()%2:return None
    P.append(last)
    if not all(any((x>>j)&1 for x in P) for j in range(p)):return None
    # N^T: B_e x A_o with even rows, nonzero cols; column parity complement M row parity
    N=[rng.randrange(1<<p) for _ in range(t-1)]
    if any(x.bit_count()%2 for x in N):return None
    last=sum((1-(m.bit_count()%2))<<i for i,m in enumerate(M))
    for x in N:last^=x
    if last.bit_count()%2:return None
    N.append(last)
    if not all(any((x>>i)&1 for x in N) for i in range(p)):return None
    n=2*p+s+t;ds=[0]*n
    def add(u,v):ds[u]|=1<<v;ds[v]|=1<<u
    # A_o 0:p ; B_o p:2p ; A_e 2p:2p+s ; B_e tail
    for i,row in enumerate(M):
        for j in range(p):
            if row>>j&1:add(i,p+j)
    for j,row in enumerate(P):
        for i in range(p):
            if row>>i&1:add(2*p+j,p+i)
    for j,row in enumerate(N):
        for i in range(p):
            if row>>i&1:add(2*p+s+j,i)
    return ds,M,P,N

def exists(ds):
    n=len(ds)
    @functools.lru_cache(None)
    def test(S):
        if not S:return True
        # Try low degree first to speed paths.
        choices=[]
        ss=S
        while ss:
            bit=ss&-ss;ss^=bit;i=bit.bit_length()-1
            d=(ds[i]&S).bit_count()
            if d==0 or d%2:choices.append((d,bit))
        return any(test(S^bit) for _,bit in sorted(choices))
    return test((1<<n)-1),test.cache_info().currsize

cnt=0;maxstates=0;num=0
for p in range(2,9):
  for s in range(1,5):
    for t in range(1,5):
      local=0
      for i in range(15000):
        obj=build(p,s,t)
        if obj is None:continue
        ds,M,P,N=obj
        n=len(ds)
        assert all(ds[i].bit_count()%2 for i in range(2*p))
        assert all(ds[i].bit_count()%2==0 for i in range(2*p,n))
        ok,sz=exists(ds)
        cnt+=1;local+=1;maxstates=max(maxstates,sz)
        if not ok:
          print('COUNTEREXAMPLE',p,s,t,ds,M,P,N,flush=True);raise SystemExit
        if local>=300:break
      num+=1
      if local:print(p,s,t,local,cnt,maxstates,flush=True)
print("PASS",cnt,"hard instances",num,"parameter combinations",maxstates,"max explored subsets",flush=True)
