"""Constructive odd-order BFM row lifting, known theorem; no Lean claim.
Uses previously explored one-unit normalized cycles for nonzero twist.
For zero twist uses C3 x C3 base then lifts both dimensions.
"""
from math import gcd
from collections import Counter
from random import Random

def edge(a,b): return tuple(sorted((a,b)))
def edges(xs): return {edge(a,b) for a,b in zip(xs,xs[1:]+xs[:1])}
def rev(m,t): return [t+1-i if 1<=i<=t else i for i in range(m)]

def unit_pair(n,x):
    # x positive folded, x>=2. Unit step 1, x may itself be a unit.
    A=gcd(n,x); m=n//A; d=x//A; t=pow(d,-1,m)
    assert A%2==m%2==1 and 2*d<m
    if d==1:
        assert A>=3
        T=A*(m-1); L=(A-1)//2
        C=[i//m+A*(i%m if (i//m)%2==0 else m-1-i%m) for i in range(n)]
        D=[([2*(i//4),2*(i//4)+1,T+2*(i//4)+1,T+2*(i//4)+2][i%4]) if i<4*L else 2*L+i-4*L for i in range(n)]
    else:
        assert 1<t<m-1
        C,D=[],[]
        for b,old,L in [(False,rev(m,t),C),(True,[t*z%m for z in rev(m,d)],D)]:
            J={j for j in range(m) if (j>=2)==b}
            def path(j):
                cols=([0] if j==0 else list(range(1,m))) if not b else ([j] if j<m-1 else [j,0,1])
                return [((r+1)+x*z)%n for r in range(A-1) for z in (cols if r%2==0 else cols[::-1])]
            for u,v in zip(old,old[1:]+old[:1]):
                L.append(x*u%n)
                if v==(u+t)%m:
                    assert u in J
                    L+=path(u)
                elif u==(v+t)%m:
                    assert v in J
                    L+=path(v)[::-1]
                else: assert (u-v)%m in [1,m-1]
    assert len(C)==len(D)==n and len(set(C))==len(set(D))==n
    assert edges(C).isdisjoint(edges(D))
    assert edges(C)|edges(D)=={edge(u,(u+s)%n) for u in range(n) for s in (1,x)}
    return C,D

def lift_rows(cycles, alpha, m, c, add, special=None):
    """Replace each wrap seam edge by a disjoint row snake, add even rows.
    special=color-specific list of wrap orientation labels only for alpha=1, c=±1.
    """
    if add==0:return cycles
    assert add>0 and add%2==0
    origins=[]
    for col,X in enumerate(cycles):
        W=[]
        for z,(u,v) in enumerate(zip(X,X[1:]+X[:1])):
            if special is not None:
                hor=special[col][z]
                if not hor: W.append(None); continue
            if u[0]==alpha-1 and v[0]==0 and v[1]==(u[1]+c)%m: W.append((u[1],False))
            elif v[0]==alpha-1 and u[0]==0 and u[1]==(v[1]+c)%m: W.append((v[1],True))
            else: W.append(None)
        origins.append(W)
    sets=[{w[0] for w in W if w is not None} for W in origins]
    assert all(sets) and sets[0].isdisjoint(sets[1]) and sets[0]|sets[1]==set(range(m)), (alpha,m,c,sets)
    ret=[]
    for X,W,J in zip(cycles,origins,sets):
        Y=[]
        for u,w in zip(X,W):
            Y.append(u)
            if w is None: continue
            j,back=w
            L=[j]; h=(j+1)%m
            while h not in J:
                L.append(h);h=(h+1)%m
            P=[(r,z) for r in range(alpha,alpha+add) for z in (L if (r-alpha)%2==0 else L[::-1])]
            Y+=P[::-1] if back else P
        ret.append(Y)
    return ret

def grid_edges(A,m,c):
    return {edge((i,j),(i,(j+1)%m)) for i in range(A) for j in range(m)}|{edge((i,j),(i+1,j)) for i in range(A-1) for j in range(m)}|{edge((A-1,j),(0,(j+c)%m)) for j in range(m)}

def check_grid(X,A,m,c):
    V={(i,j) for i in range(A) for j in range(m)}
    assert all(len(C)==len(V) and set(C)==V for C in X)
    assert edges(X[0]).isdisjoint(edges(X[1])) and edges(X[0])|edges(X[1])==grid_edges(A,m,c)

def base_grid3():
    V=[(i,j) for i in range(3) for j in range(3)]; E=grid_edges(3,3,0)
    nbr={u:[v for v in V if edge(u,v) in E] for u in V}
    def dfs(P):
        if len(P)==9:
            if edge(P[-1],P[0]) not in E:return
            F=E-edges(P); Q=[V[0]]
            while len(Q)<9:
                N=[v for v in nbr[Q[-1]] if v not in Q and edge(Q[-1],v) in F]
                if not N:return
                Q.append(N[0])
            if len(edges(Q))!=9 or edges(Q)!=F:return
            for W in (P,Q):
                if not any(edge((2,j),(0,j)) in edges(W) for j in range(3)):return
                if not any(edge((i,2),(i,0)) in edges(W) for i in range(3)):return
            return [P,Q]
        for v in nbr[P[-1]]:
            if v not in P:
                Z=dfs(P+[v])
                if Z:return Z
    X=dfs([V[0]]);assert X
    return X
BASE=base_grid3()

def grid_pair(A,m,c):
    assert A>=3 and A%2==m%2==1 and m>=3 and 0<=c<m
    if c==0:
        X=lift_rows(BASE,3,3,0,A-3)
        check_grid(X,A,3,0)
        X=[[(j,i) for i,j in C] for C in X]
        X=lift_rows(X,3,A,0,m-3)
        X=[[(j,i) for i,j in C] for C in X]
    else:
        special=None
        if c in (1,m-1):
            X=[[(0,j) for j in range(m)] for _ in range(2)]
            special=[[j==0 for j in range(m)],[j!=0 for j in range(m)]]
        else:
            X=[[(0,j) for j in C] for C in unit_pair(m,min(c,m-c))]
        X=lift_rows(X,1,m,c,A-1,special)
    check_grid(X,A,m,c)
    return X

def actual_pair(n,a,b,return_cycles=False):
    assert n%2==1 and 0<a<b<n/2 and gcd(n,gcd(a,b))==1
    A=gcd(n,a); m=n//A; d=a//A; c=b*pow(d,-1,m)%m
    if A==1:
        x=b*pow(a,-1,n)%n; C,D=unit_pair(n,min(x,n-x))
        X=[[a*z%n for z in W] for W in (C,D)]
    else:
        X=[[ (r*b+j*a)%n for r,j in W] for W in grid_pair(A,m,c)]
    assert all(len(W)==n and len(set(W))==n for W in X)
    assert edges(X[0]).isdisjoint(edges(X[1]))
    assert edges(X[0])|edges(X[1])=={edge(i,(i+s)%n) for i in range(n) for s in (a,b)}
    return X if return_cycles else (A,m,c)

def main():
    cnt=Counter()
    for n in range(9,1000,2):
        for a in range(1,(n-1)//2-1):
            b=a+2
            if gcd(n,a)==1 or gcd(n,b)==1:continue
            A,m,c=actual_pair(n,a,b)
            cnt['consecutive_both_nonunit']+=1;cnt['edges']+=2*n;cnt['zero_twist']+=c==0;cnt['parallel_twist']+=c in (1,m-1)
    R=Random(100)
    for n in range(9,400,2):
        for _ in range(20):
            a,b=sorted(R.sample(range(1,(n+1)//2),2))
            if gcd(n,gcd(a,b))>1:continue
            A,m,c=actual_pair(n,a,b)
            cnt['general_connected']+=1;cnt['edges']+=2*n
    print('C3xC3 base',BASE)
    print('PASS',dict(cnt),flush=True)
if __name__=='__main__':main()
