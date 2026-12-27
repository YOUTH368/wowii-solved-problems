import itertools as it
from functools import lru_cache
from collections import defaultdict
from random import Random
from time import perf_counter
INF=10**9
def bad(early,late,typ):
    return int(early>0 and early%2==0 and (typ=="A" or late>0))
def sig(i,j): return (i%2,i==0,j==0)
def merge(a,b): return tuple((x[0]^y[0],x[1] and y[1],x[2] and y[2]) for x,y in zip(a,b))
def scost(s,typ): return int(s[0]==0 and not s[1] and (typ=="A" or not s[2]))
def exact(adj,typ):
    n=len(adj); allv=(1<<n)-1
    d=[INF]*(1<<n); d[0]=0
    for M in range(1<<n):
        todo=allv^M
        while todo:
            b=todo & -todo; todo^=b; j=b.bit_length()-1
            c=bad((adj[j]&M).bit_count(),(adj[j]&(allv^M)).bit_count(),typ)
            d[M|b]=min(d[M|b],d[M]+c)
    return d[-1]
def ordercost(adj,order,typ):
    n=len(adj); assert sorted(order)==list(range(n))
    M=0; c=0; allv=(1<<n)-1
    for j in order:
        c+=bad((adj[j]&M).bit_count(),(adj[j]&(allv^M)).bit_count(),typ); M|=1<<j
    return c
def clique_table(m,CN,perm,typ):
    k=len(perm); states={(0,()):(0,())}; b=0
    for g in range(k+1):
        c=CN.bit_count()-b
        F=[0]
        for r in range(m): F.append(F[-1]+bad(r+b,m-1-r+c,typ))
        # alternate formulation prefix -> arrays, running min
        groups=defaultdict(dict)
        for (a,s),(val,path) in states.items():
            groups[s][a]=(val,path)
        nxt={}
        for s,dd in groups.items():
            rmin=(INF,None,None)
            for q in range(m+1):
                if q in dd:
                    v,path=dd[q]
                    if v-F[q]<rmin[0]: rmin=(v-F[q],q,path)
                if rmin[1] is None: continue
                # independently verify minimum attained and exact on each step
                target=min((v+F[q]-F[a] for a,(v,_) in dd.items() if a<=q),default=INF)
                assert rmin[0]+F[q]==target
                S=s+((sig(q,m-q) if (CN>>perm[g])&1 else sig(0,0)),) if g<k else s
                key=(q,S); v=rmin[0]+F[q]
                if key not in nxt or v<nxt[key][0]: nxt[key]=(v,rmin[2]+(q,))
        states=nxt
        if g<k: b+=(CN>>perm[g])&1
    table={s:(v,p) for (q,s),(v,p) in states.items() if q==m}
    # Exhaustive gap comparison, including each signature
    check={}
    for path in it.combinations_with_replacement(range(m+1),k):
        bs=0; val=0; a=0; ss=[]
        for g,q in enumerate(path+(m,)):
            cs=CN.bit_count()-bs
            val+=sum(bad(r+bs,m-1-r+cs,typ) for r in range(a,q))
            if g<k:
                adj=(CN>>perm[g])&1
                ss.append(sig(q,m-q) if adj else sig(0,0)); bs+=adj
            a=q
        ss=tuple(ss); check[ss]=min(check.get(ss,INF),val)
    assert check=={s:v for s,(v,_) in table.items()}
    return table
def build(k,edgemask,cls):
    n=k+sum(m for m,_ in cls); adj=[0]*n
    def add(i,j): adj[i]|=1<<j;adj[j]|=1<<i
    for t,(i,j) in enumerate(it.combinations(range(k),2)):
        if edgemask>>t&1: add(i,j)
    a=k
    for m,CN in cls:
        for i,j in it.combinations(range(a,a+m),2): add(i,j)
        for j in range(a,a+m):
            for i in range(k):
                if CN>>i&1:add(i,j)
        a+=m
    return adj
def solve(k,edgemask,cls,typ):
    adj=build(k,edgemask,cls); best=INF; bestorder=None
    for perm in it.permutations(range(k)):
        D={(sig(0,0),)*k:(0,())}
        for m,CN in cls:
            table=clique_table(m,CN,perm,typ); N={}
            for a,(v,paths) in D.items():
                for b,(w,p) in table.items():
                    s=merge(a,b); q=v+w
                    if s not in N or q<N[s][0]: N[s]=(q,paths+(p,))
            D=N
        fixed=[]; prev=0
        for i in perm:
            fixed.append(sig((adj[i]&prev).bit_count(),(adj[i]&((1<<k)-1)&~prev).bit_count()))
            prev|=1<<i
        for a,(v,paths) in D.items():
            V=v+sum(scost(s,typ) for s in merge(a,fixed))
            if V<best:
                gapp=[[] for _ in range(k+1)]; curr=k
                for (m,_),path in zip(cls,paths):
                    old=0
                    for g,new in enumerate(path):
                        gapp[g].extend(range(curr+old,curr+new)); old=new
                    curr+=m
                order=[]
                for g in range(k+1):
                    order+=gapp[g]
                    if g<k:order.append(perm[g])
                assert ordercost(adj,order,typ)==V
                best,bestorder=V,order
    assert best==exact(adj,typ),(k,edgemask,cls,typ,best,exact(adj,typ))
    return best,bestorder
@lru_cache(None)
def specs(k,rem,lo=(1,0)):
    if rem==0: return ((),)
    ans=[]
    for m in range(1,rem+1):
        for cn in range(1<<k):
            cur=(m,cn)
            if cur<lo:continue
            for tail in specs(k,rem-m,cur): ans.append((cur,)+tail)
    return tuple(ans)
start=perf_counter()
N=0
for n in range(8):
    for k in range(min(3,n)+1):
        for cls in specs(k,n-k):
            for em in range(1<<(k*(k-1)//2)):
                for typ in ['A','B']:
                    solve(k,em,cls,typ);N+=1
print("exhaustive n=0..7 k=0..min(3,n)",N,"objective+witness checks; all PASS",round(perf_counter()-start,3),"sec",flush=True)
rng=Random(220902)
for j in range(150):
    k=rng.randrange(5); rem=rng.randrange(10-k+1); cls=[]
    while rem:
        m=rng.randrange(1,rem+1);rem-=m;cls.append((m,rng.randrange(1<<k)))
    em=rng.randrange(1<<(k*(k-1)//2))
    for typ in ['A','B']:solve(k,em,tuple(cls),typ)
print("random n<=10,k<=4, 300 tests with DP & witness PASS",round(perf_counter()-start,3),"sec",flush=True)
