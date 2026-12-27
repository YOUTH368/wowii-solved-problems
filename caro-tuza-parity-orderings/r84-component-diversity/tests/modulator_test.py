"""Small tests of the connected bounded-ND obstruction/branch algorithm."""
import itertools as it
import random
from collections import deque

def twins(A,V,u,v):
    return all(bool(A[u]>>w&1)==bool(A[v]>>w&1) for w in V if w not in (u,v))

def types(A,V):
    C=[]
    for u in V:
        for cl in C:
            if twins(A,V,u,cl[0]): cl.append(u);break
        else:C.append([u])
    assert all(twins(A,V,u,v) for cl in C for u,v in it.combinations(cl,2))
    assert all(not twins(A,V,u,v) for D,E in it.combinations(C,2) for u in D for v in E)
    return C

def components(A,V):
    left=set(V);out=[]
    while left:
        q=[left.pop()]
        for u in q:
            N=[v for v in left if A[u]>>v&1]
            left.difference_update(N);q.extend(N)
        out.append(q)
    return out

def shortest(A,V,u):
    q=[u];p={u:None}
    for x in q:
        for y in V:
            if y not in p and A[x]>>y&1:p[y]=x;q.append(y)
    return p

def path(p,u):
    ans=[]
    while u is not None:ans.append(u);u=p[u]
    return ans[::-1]

def obstruction(A,V,t):
    for C in components(A,V):
        T=types(A,C)
        if len(T)<=t:continue
        r=t+1+t*(t+1)//2
        b=max(t+3,1+(r-1)*(t+1))
        W=None
        for u in C:
            p=shortest(A,C,u)
            for v in C:
                P=path(p,v)
                if len(P)>=t+3:W=P[:t+3];break
            if W is not None:break
        if W is None:
            R=[cl[0] for cl in T[:t+1]];anchors=set(R)
            for u,v in it.combinations(R,2):
                anchors.add(next(w for w in C if w not in (u,v) and bool(A[u]>>w&1)!=bool(A[v]>>w&1)))
            p=shortest(A,C,R[0]);W=sorted({v for u in anchors for v in path(p,u)})
        assert len(W)<=b
        assert len(components(A,W))==1 and len(types(A,W))>t
        return W
    return None

def find(A,V,k,t):
    if t==0:return set(V) if len(V)<=k else None
    W=obstruction(A,V,t)
    if W is None:return set()
    if k==0:return None
    for w in W:
        S=find(A,[v for v in V if v!=w],k-1,t)
        if S is not None:return S|{w}
    return None

def valid(A,V,S,t):
    return all(len(types(A,C))<=t for C in components(A,[v for v in V if v not in S]))

def main():
    r=random.Random(841129)
    comparisons=0
    for itn in range(500):
        n=r.randrange(13);V=list(range(n));A=[0]*n
        density=r.random()
        for u,v in it.combinations(V,2):
            if r.random()<density:A[u]|=1<<v;A[v]|=1<<u
        for t in range(5):
            k=r.randrange(min(4,n)+1)
            S=find(A,V,k,t)
            want=any(valid(A,V,T,t) for j in range(k+1) for T in it.combinations(V,j))
            assert (S is not None)==want
            if S is not None:assert len(S)<=k and valid(A,V,S,t)
            comparisons+=1
    print("PASS",comparisons,"modulator existence/witness comparisons on 500 random graphs n<=12; thresholds t=0,...,4")
if __name__=="__main__":main()
