"""Small exact tests of the component/automaton reduction.
This enumerates label-count states, not the fixed-dimensional Lenstra ILP.
The Euler checks reconstruct words from actual walks' transition multiplicities;
they do not establish the general Euler theorem or FPT runtime.
"""
import itertools as it
import random
from collections import defaultdict, Counter
from functools import lru_cache

def violation(q,r,B):
    return int(q>0 and q%2==0 and (not B or r>0))

def score(A,w,B):
    assert sorted(w)==list(range(len(A)))
    s=0; val=0
    for v in w:
        val+=violation((A[v]&s).bit_count(),(A[v]&~s).bit_count(),B)
        s|=1<<v
    return val

def brute(A,B):
    n=len(A); d=[n+1]*(1<<n); d[0]=0
    for s in range(1<<n):
        for v in range(n):
            if not s>>v&1:
                t=s|1<<v
                d[t]=min(d[t],d[s]+violation((A[v]&s).bit_count(),(A[v]&~s).bit_count(),B))
    return d[-1]

def join(a,b):
    return tuple((p^q,z and w,o and t) for (p,z,o),(q,w,t) in zip(a,b))

def prepare(A,C,p):
    # Refine supplied local classes by exact S-neighbourhood.
    classes=[]
    for D in C:
        buckets={}
        for v in D:
            T=tuple(bool(A[v]>>u&1) for u in p)
            buckets.setdefault(T,[]).append(v)
        classes.extend(buckets.values())
    d=len(classes)
    classes.extend([v] for v in p)
    H=[]
    for i,U in enumerate(classes):
        row=[]
        for j,V in enumerate(classes):
            if i==j:
                e=len(U)>=2 and bool(A[U[0]]>>U[1]&1)
                assert all(bool(A[u]>>v&1)==e for u,v in it.combinations(U,2))
            else:
                e=bool(A[U[0]]>>V[0]&1)
                assert all(bool(A[u]>>v&1)==e for u in U for v in V)
            row.append(int(e))
        H.append(row)
    return classes,H,d

def local_table(A,C,p,B):
    classes,H,d=prepare(A,C,p); M=tuple(map(len,classes)); l=len(M)
    @lru_cache(None)
    def solve(used,live,g):
        if used==M:
            return {(): (0,())} if live==0 and g==len(p) else {}
        out={}
        for a in range(l):
            if used[a]==M[a] or not live>>a&1: continue
            if a>=d and a!=d+g: continue
            U=list(used); U[a]+=1; U=tuple(U)
            for L in (live,live&~(1<<a)):
                # No assumption here that live matches remaining counts.
                # Erroneous choices are rejected by legal emissions/terminal.
                q=sum(used[b] for b in range(l) if H[a][b])
                r=sum((L>>b)&1 for b in range(l) if H[a][b])
                if a<d: cost=violation(q,r,B); sig=()
                else:
                    q=sum(used[b] for b in range(d) if H[a][b])
                    r=sum((L>>b)&1 for b in range(d) if H[a][b])
                    cost=0; sig=((q%2,q==0,r==0),)
                for t,(c,w) in solve(U,L,g+(a>=d)).items():
                    key=sig+t
                    cand=(c+cost,(a,)+w)
                    if key not in out or cand[0]<out[key][0]:out[key]=cand
        return out
    return solve((0,)*l,(1<<l)-1,0),classes,H,d

def local_actual(A,w,p,B):
    i={v:j for j,v in enumerate(w)}
    assert tuple(v for v in w if v in p)==p
    cost=0; sig=[]
    for j,v in enumerate(w):
        prev=tuple(u for u in w[:j] if A[v]>>u&1)
        nex=tuple(u for u in w[j+1:] if A[v]>>u&1)
        if v in p:
            a=sum(u not in p for u in prev); b=sum(u not in p for u in nex)
            sig.append((a%2,a==0,b==0))
        else: cost+=violation(len(prev),len(nex),B)
    return tuple(sig),cost

def physical(classes,w):
    queues=[iter(c) for c in classes]
    return tuple(next(queues[a]) for a in w)

def actual_table(A,C,p,B):
    vertices=[v for D in C for v in D]+list(p); out={}
    for w in it.permutations(vertices):
        if tuple(v for v in w if v in p)!=p:continue
        s,c=local_actual(A,w,p,B)
        if s not in out or c<out[s]:out[s]=c
    return out

def euler_reconstruct(w,l,d,rng):
    M=Counter(w); P=[0]*l
    def flags(g):
        return (g,tuple((P[a]%2,P[a]>0,P[a]<M[a]) for a in range(l)))
    g=0; q0=flags(g); arcs=defaultdict(list); q=q0
    for a in w:
        P[a]+=1; g+=(a>=d)
        r=flags(g); arcs[q].append((a,r)); q=r
    qf=q
    for edges in arcs.values():rng.shuffle(edges)
    stack=[(None,q0)]; rev=[]
    while stack:
        a,q=stack[-1]
        if arcs[q]:stack.append(arcs[q].pop())
        else:rev.append(stack.pop())
    path=list(reversed(rev)); assert path[0]==(None,q0) and path[-1][1]==qf
    assert all(not x for x in arcs.values())
    result=tuple(a for a,q in path[1:])
    assert Counter(result)==Counter(w)
    return result

def solve(A,S,Cs,B,rng,verify_tables):
    best=None; checks=0; euler_checks=0
    for p in it.permutations(S):
        zero=((0,True,True),)*len(S)
        dp={zero:(0,())}
        for C in Cs:
            tab,cls,H,d=local_table(A,C,p,B)
            if verify_tables and sum(map(len,C))+len(p)<=7:
                expected=actual_table(A,C,p,B)
                assert {s:c for s,(c,w) in tab.items()}==expected
                checks+=1
            witness={}
            for s,(c,w) in tab.items():
                order=physical(cls,w)
                assert local_actual(A,order,p,B)==(s,c)
                new=euler_reconstruct(w,len(cls),d,rng)
                order=physical(cls,new)
                assert local_actual(A,order,p,B)==(s,c)
                euler_checks+=1
                witness[s]=c,order
            nxt={}
            for a,(x,h) in dp.items():
                for b,(y,w) in witness.items():
                    z=join(a,b); cost=x+y
                    if z not in nxt or cost<nxt[z][0]:nxt[z]=(cost,h+(w,))
            dp=nxt
        for s,(c,words) in dp.items():
            for j,v in enumerate(p):
                x=sum((A[v]>>u)&1 for u in p[:j]); y=sum((A[v]>>u)&1 for u in p[j+1:])
                parity,z,o=s[j]
                c+=int((x%2)^parity==0 and not(z and x==0) and (not B or not(o and y==0)))
            if best is None or c<best[0]:
                gaps=[[] for _ in range(len(p)+1)]
                for w in words:
                    g=0
                    for a in w:
                        if a in S:g+=1
                        else:gaps[g].append(a)
                order=[]
                for j,L in enumerate(gaps):
                    order.extend(L)
                    if j<len(p):order.append(p[j])
                best=c,order
    return best,checks,euler_checks

def main():
    rng=random.Random(841287); cases=0; local=0; euler=0; nonuniform=0
    for ix in range(250):
        n=rng.randrange(0,10); k=rng.randrange(0,min(n,3)+1); S=list(range(k))
        A=[0]*n; Cs=[]
        def edge(v,w):A[v]|=1<<w; A[w]|=1<<v
        # Arbitrary partition of outside vertices into local ND classes,
        # arbitrary homogeneous internal cross edges, arbitrary adjacency to S.
        for v in range(k,n):
            if Cs and rng.randrange(3):
                C=rng.choice(Cs)
                if rng.randrange(2):rng.choice(C).append(v)
                else:C.append([v])
            else:Cs.append([[v]])
        for v,w in it.combinations(S,2):
            if rng.randrange(2):edge(v,w)
        for C in Cs:
            for D in C:
                if rng.randrange(2):
                    for v,w in it.combinations(D,2):edge(v,w)
                for v in D:
                    for s in S:
                        if rng.randrange(2):edge(v,s)
                if len({tuple(A[v]>>s&1 for s in S) for v in D})>1:nonuniform+=1
            for D,E in it.combinations(C,2):
                if rng.randrange(2):
                    for v in D:
                        for w in E:edge(v,w)
        # Blocks may contain several true components; no cross-block edges is
        # sufficient for theorem, and that more general decomposition is tested.
        for B in (False,True):
            (got,w),L,E=solve(A,S,Cs,B,rng,True)
            exp=brute(A,B)
            assert got==exp==score(A,w,B),(A,S,Cs,B,got,exp,w)
            cases+=1;local+=L;euler+=E
    print("PASS",cases,"global exact optimum/witness comparisons;",local,"complete local-table comparisons;",euler,"Euler reconstructed witnesses;",nonuniform,"nonuniform original classes")

if __name__=="__main__":main()
