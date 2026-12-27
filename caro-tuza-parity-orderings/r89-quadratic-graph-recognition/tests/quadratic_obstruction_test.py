"""Independent finite corroboration of the quadratic connected obstruction.
Uses direct adjacency, BFS and the linear anchor insertion argument.
No numerical test is used in the Lean proof.
"""
from itertools import combinations
from collections import deque
from random import Random

def twin(A,V,u,v):
    return all((w in A[u])==(w in A[v]) for w in V if w!=u and w!=v)

def reps(A,V):
    R=[]
    for u in V:
        if not any(twin(A,V,u,v) for v in R):R.append(u)
    assert all(not twin(A,V,u,v) for u,v in combinations(R,2))
    assert all(any(twin(A,V,u,v) for v in R) for u in V)
    return R

def comps(A,V):
    unseen=set(V);out=[]
    while unseen:
        root=min(unseen);unseen.remove(root);q=[root]
        for u in q:
            new=sorted(A[u]&unseen);unseen.difference_update(new);q.extend(new)
        out.append(q)
    return out

def bfs(A,V,u):
    allowed=set(V);p={u:None};q=deque([u])
    while q:
        x=q.popleft()
        for y in sorted(A[x]&allowed):
            if y not in p:p[y]=x;q.append(y)
    return p

def path(par,v):
    out=[]
    while v is not None:out.append(v);v=par[v]
    return out[::-1]

def build(A,V,R,t):
    assert len(R)==t+1 and len(set(R))==len(R)
    long=None
    for u in V:
        p=bfs(A,V,u)
        assert len(p)==len(V)
        for v in V:
            P=path(p,v)
            if len(P)>=t+3:
                long=P[:t+3];break
        if long is not None:break
    if long is not None:
        W=long;Q=W;kind="long"
        assert all((v in A[u])==(j==i+1) for i,u in enumerate(W) for j,v in enumerate(W) if i<j)
        anchors=None
    else:
        U=list(R)
        # Maintain separation of the already-processed representatives within U.
        for i,u in enumerate(R):
            old=[r for r in R[:i] if twin(A,U,u,r)]
            assert len(old)<=1
            if old:
                r=old[0]
                w=next(z for z in V if z not in (u,r) and (z in A[u])!=(z in A[r]))
                assert w not in U
                U.append(w)
            assert all(not twin(A,U,u,v) for u,v in combinations(R[:i+1],2))
        assert len(U)<=2*t+1
        s=U[0];p=bfs(A,V,s);W=[s]
        for u in U[1:]:
            P=path(p,u);assert len(P)-1<=t+1
            W.extend(P[1:])
        assert len(W)<=1+2*t*(t+1)
        assert set(U)<=set(W)
        Q=R;kind="short";anchors=len(U)
    assert set(W)<=set(V);assert len(comps(A,W))==1
    assert set(Q)<=set(W) and len(set(Q))==len(Q) and len(Q)>t
    assert all(not twin(A,W,u,v) for u,v in combinations(Q,2))
    assert len(W)<=max(t+3,1+2*t*(t+1))
    return W,Q,kind,anchors

def graph_from_bits(n,bits):
    A=[set() for _ in range(n)]
    for i,(u,v) in enumerate(combinations(range(n),2)):
        if bits>>i&1:A[u].add(v);A[v].add(u)
    return A

def main():
    rng=Random(8911);calls=0;long=0;short=0;hit_checks=0
    graphs=[graph_from_bits(n,b) for n in range(1,6) for b in range(1<<(n*(n-1)//2))]
    for _ in range(600):
        n=rng.randrange(6,21);p=rng.random()
        A=[set() for _ in range(n)]
        for u,v in combinations(range(n),2):
            if rng.random()<p:A[u].add(v);A[v].add(u)
        graphs.append(A)
    for A in graphs:
        for V in comps(A,range(len(A))):
            T=reps(A,V)
            for t in range(1,len(T)):
                R=T[:t+1]
                W,Q,kind,_=build(A,V,R,t)
                calls+=1;long+=kind=="long";short+=kind=="short"
                free=sorted(set(V)-set(W))
                if len(A)<=5:
                    subsets=[{free[i] for i in range(len(free)) if mask>>i&1} for mask in range(1<<len(free))]
                else:
                    subsets=[set(),set(free),{v for v in free if rng.randrange(2)}]
                for D in subsets:
                    C=next(C for C in comps(A,set(V)-D) if W[0] in C)
                    assert set(W)<=set(C)
                    assert len(reps(A,C))>t
                    hit_checks+=1
    print(f"PASS {calls} connected obstruction comparisons ({long} long-path, {short} short-anchor) on {len(graphs)} graphs; {hit_checks} deletion-hit checks; quadratic bound exact check for all.")

if __name__=="__main__":main()
