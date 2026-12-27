import itertools, random

def brute(adj,B):
    n=len(adj); d=[10**9]*(1<<n); d[0]=0
    for s in range(1<<n):
        for v in range(n):
            if not s>>v&1:
                q=(adj[v]&s).bit_count(); r=(adj[v]&~s).bit_count()
                t=s|1<<v
                d[t]=min(d[t],d[s]+int(q>0 and q%2==0 and (not B or r>0)))
    return d[-1]

def score(adj, order, B):
    assert sorted(order)==list(range(len(adj)))
    s=0; cost=0
    for v in order:
        q=(adj[v]&s).bit_count(); r=(adj[v]&~s).bit_count()
        cost+=int(q>0 and q%2==0 and (not B or r>0))
        s|=1<<v
    return cost

def solve(adj,S,cliques,B):
    k=len(S); best=None; inf=10**9
    def join(a,b):
        return tuple((p^q,z and w,o and t) for (p,z,o),(q,w,t) in zip(a,b))
    zero=tuple((0,True,True) for _ in S)
    for p in itertools.permutations(S):
        # Store direct allocations for small reproducibility tests.
        # Production implementation uses ordinary backpointers as theorem.
        total={zero:(0,[])}
        for C in cliques:
            m=len(C); T=[bool(adj[C[0]]>>v&1) for v in p]
            dp={():[(0,[])]+[(inf,None)]*m}
            for g in range(k+1):
                before=sum(T[:g]); after=sum(T[g:]); F=[0]
                for q in range(m):
                    a=q+before
                    F.append(F[-1]+int(a>0 and a%2==0 and (not B or m-1-q+after>0)))
                new={}
                for sig,arr in dp.items():
                    low=inf; arg=None
                    for q in range(m+1):
                        value,alloc=arr[q]
                        if alloc is not None and value-F[q]<low:
                            low=value-F[q]; arg=alloc
                        if arg is None: continue
                        cost=low+F[q]
                        if g<k:
                            z=(q%2,q==0,q==m) if T[g] else (0,True,True)
                            sig2=sig+(z,)
                        else: sig2=sig
                        if sig2 not in new:new[sig2]=[(inf,None)]*(m+1)
                        if cost<new[sig2][q][0]:
                            new[sig2][q]=(cost,arg+[q])
                dp=new
            tt={}
            for a,(acost,allds) in total.items():
                for b,arr in dp.items():
                    val,allocation=arr[m]
                    if allocation is None:continue
                    v=join(a,b); cand=acost+val
                    if v not in tt or cand<tt[v][0]:
                        tt[v]=(cand,allds+[allocation])
            total=tt
        for sig,(cost,allocs) in total.items():
            for j,v in enumerate(p):
                pv=sum((adj[v]>>u)&1 for u in p[:j])
                nv=sum((adj[v]>>u)&1 for u in p[j+1:])
                q,z,o=sig[j]
                cost+=int(((pv%2)^q)==0 and not(z and pv==0) and (not B or not(o and nv==0)))
            if best is None or cost<best[0]:
                order=[]
                for g in range(k+1):
                    for C,A in zip(cliques,allocs):
                        a=A[g-1] if g else 0
                        order.extend(C[a:A[g]])
                    if g<k:order.append(p[g])
                best=(cost,order)
    return best

def main():
    r=random.Random(8298); cases=0
    for i in range(500):
        k=r.randrange(5); n=r.randrange(max(1,k),10)
        S=list(range(k)); C=[]
        for v in range(k,n):
            if C and r.randrange(2):r.choice(C).append(v)
            else:C.append([v])
        adj=[0]*n
        def edge(v,w):adj[v]|=1<<w; adj[w]|=1<<v
        for v,w in itertools.combinations(S,2):
            if r.randrange(2):edge(v,w)
        for c in C:
            for v,w in itertools.combinations(c,2):edge(v,w)
            for s in S:
                if r.randrange(2):
                    for v in c:edge(v,s)
        for B in (False,True):
            got,order=solve(adj,S,C,B); exp=brute(adj,B)
            assert got==exp==score(adj,order,B),(adj,S,C,B,got,exp,order)
            cases+=1
    print("PASS",cases,"exact optimum and witness comparisons on 500 random twin-cover graphs n<=9,k<=4")

if __name__=="__main__":main()
