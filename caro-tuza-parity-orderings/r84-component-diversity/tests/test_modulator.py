"""Independent connected bounded-neighborhood-diversity modulator certificate test."""
from itertools import combinations
from collections import deque
from functools import lru_cache
from random import Random

def solve(A,ts):
    n=len(A)
    full=(1<<n)-1
    def bits(x):
        while x:
            lb=x&-x
            yield lb.bit_length()-1
            x^=lb
    @lru_cache(None)
    def components(mask):
        ans=[]
        left=mask
        while left:
            f=left&-left; c=0;left^=f
            while f:
                v=(f&-f).bit_length()-1
                f^=1<<v;c|=1<<v
                new=A[v]&left; f|=new;left^=new
            ans.append(c)
        return tuple(ans)
    @lru_cache(None)
    def reps(mask):
        R=[]
        for v in bits(mask):
            if all((A[v]^A[u])&mask&~((1<<v)|(1<<u)) for u in R):
                R.append(v)
        return tuple(R)
    def bad(mask,t):
        return any(len(reps(c))>t for c in components(mask))
    @lru_cache(None)
    def bads(mask):
        return max((len(reps(c)) for c in components(mask)),default=0)
    def paths(c,v):
        path={v:[v]}; q=deque([v])
        while q:
            u=q.popleft()
            for z in bits(A[u]&c):
                if z not in path:
                    path[z]=path[u]+[z];q.append(z)
        return path
    def cert(c,t):
        assert len(reps(c))>t
        if t==0:
            W=1<<next(bits(c));case=0
        else:
            D=0;allpaths={}
            for v in bits(c):
                p=paths(c,v);allpaths[v]=p
                for v2,x in p.items():
                    if len(x)>=t+3:
                        W=sum(1<<u for u in x[:t+3]);case=1
                        assert len(reps(W))==t+3
                        return W,case
                    D=max(D,len(x)-1)
            assert D<=t+1
            R=reps(c)[:t+1]; P=set(R)
            for u,v in combinations(R,2):
                diff=(A[u]^A[v])&c&~((1<<u)|(1<<v))
                assert diff
                P.add(next(bits(diff)))
            w=set()
            for v in P:w.update(allpaths[R[0]][v])
            W=sum(1<<u for u in w);case=2
            assert W.bit_count()<=1+(t+1)*(t+(t+1)*t//2)
        assert len(components(W))==1 and len(reps(W))>t
        return W,case
    counts=[0,0,0]
    for t in ts:
        @lru_cache(None)
        def opt(mask):
            for c in components(mask):
                if len(reps(c))>t:
                    w,case=cert(c,t)
                    counts[case]+=1
                    # An unaffected certificate stays connected and too diverse.
                    for sub in range(full+1):
                        if sub&mask==sub and not sub&w:
                            assert bad(mask^sub,t)
                    return 1+min(opt(mask^(1<<u)) for u in bits(w))
            return 0
        witnessopt=opt(full)
        brute=min(n-m.bit_count() for m in range(full+1) if bads(m)<=t)
        assert witnessopt==brute,(A,t,witnessopt,brute)
    return counts

def main():
    tests=0;counts=[0,0,0]
    for n in range(6):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            A=[0]*n
            for i,(u,v) in enumerate(E):
                if mask>>i&1:A[u]|=1<<v;A[v]|=1<<u
            ts=list(range(n+1))
            c=solve(A,ts)
            counts=[a+b for a,b in zip(counts,c)];tests+=len(ts)
    r=Random(1572)
    for i in range(160):
        n=r.randrange(6,9); A=[0]*n
        p=r.random()
        for u,v in combinations(range(n),2):
            if r.random()<p:A[u]|=1<<v;A[v]|=1<<u
        ts=list(range(n+1))
        c=solve(A,ts);counts=[a+b for a,b in zip(counts,c)];tests+=len(ts)
    print(f'{tests} optimal modulator comparisons PASS; tested certificates t=0/long path/short diameter {counts}')
if __name__=='__main__':main()
