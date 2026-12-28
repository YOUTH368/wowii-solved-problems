from math import gcd
from random import Random
from collections import Counter
from itertools import product

# Edmonds' augmenting-path algorithm on small compatibility test graphs.
def matching(A):
    n=len(A); match=[-1]*n
    for root in range(n):
        if match[root]!=-1:continue
        p=[-1]*n; base=list(range(n));used=[False]*n;used[root]=True;q=[root]
        def lca(a,b):
            seen=[False]*n
            while True:
                a=base[a];seen[a]=True
                if match[a]==-1:break
                a=p[match[a]]
            while True:
                b=base[b]
                if seen[b]:return b
                b=p[match[b]]
        def mark(v,b,child,bl):
            while base[v]!=b:
                bl[base[v]]=bl[base[match[v]]]=True
                p[v]=child;child=match[v];v=p[match[v]]
        finish=-1
        for v in q:
            for u in A[v]:
                if base[v]==base[u] or match[v]==u:continue
                if u==root or (match[u]!=-1 and p[match[u]]!=-1):
                    b=lca(v,u);bl=[False]*n;mark(v,b,u,bl);mark(u,b,v,bl)
                    for i in range(n):
                        if bl[base[i]]:
                            base[i]=b
                            if not used[i]:used[i]=True;q.append(i)
                elif p[u]==-1:
                    p[u]=v
                    if match[u]==-1:finish=u;break
                    u=match[u];used[u]=True;q.append(u)
            if finish!=-1:break
        if finish!=-1:
            v=finish
            while v!=-1:
                pv=p[v];ppv=match[pv] if pv!=-1 else -1
                match[v]=pv
                if pv!=-1:match[pv]=v
                v=ppv
    return [(i,j) for i,j in enumerate(match) if i<j]

def can_pair(n,L):
    m=len(L);A=[[] for _ in range(m+(m%2))]
    for i in range(m):
        for j in range(i+1,m):
            if gcd(n,gcd(L[i],L[j]))==1:A[i].append(j);A[j].append(i)
        if m%2 and gcd(n,L[i])==1:A[i].append(m);A[m].append(i)
    P=matching(A)
    return len(P)*2==len(A),P

def odd_allowed(k):
    r=3*(k+1)//4 if k%4==3 else (3*k+1)//4
    def J(i):return (i if i<r else i-1) if k%4==3 else (i-1 if i<r else i-2)
    return {i for i in range(1,k+1) if i>=2 and i!=r and 3*i>=k+5 and J(i)-1+2*i!=(k+2*r-2 if k%4==3 else k+2*r)}

def odd_layers(k,T):
    return [[2*i-1+int(i in T) for i in range(1,k+1)],[2*i-int(i in T) for i in range(1,k+1)]]

def even_layers(h,T):
    L=[[],[]]
    for j in range(2*h):
        r=h+j+1 if j<h else 2*h-j
        a,b=2*r-1,2*r if j<h else (2*h if j==2*h-1 else 2*r-2)
        if j in T:a,b=b,a
        L[0].append(a);L[1].append(b)
    return L

def even_allowed(h):
    free=set(range(h//3,h//3+h));D={j:2*h-3*j-3 for j in range((2*h+2)//9,h//3)}
    return free,D

def fixed(n,L):
    k=len(L[0]);B=list(zip(range(0,k-1,2),range(1,k,2))) if k%2==0 else [(k-2*j-2,k-2*j-1) for j in range(k//2)]
    return all(gcd(n,gcd(ll[i],ll[j]))==1 for ll in L for i,j in B)

def full(n,L):return all(can_pair(n,ll)[0] for ll in L)


rng=Random(108)
def support(n):
    P=[]
    while n>1:
      p=2
      while n%p: p+=1
      P.append(p)
      while n%p==0:n//=p
    return P
cnt=0; gains=0; failures=0
for k in range(2,241):
    n=4*k+1; P=support(n)
    if len(P)!=3:continue
    X=list(range(1,2*k+1)); D=[x for x in X if x%3==0]; ND=[x for x in X if x%3]
    for _ in range(5):
        S=sorted(rng.sample(X,k))
        assert can_pair(n,S)[0]==(n%3!=0 or sum(x%3==0 for x in S)<=k//2)
        cnt+=1
    if n%3==0:
        for count in (max(0,k//2-1),k//2,k//2+1):
            if count<=len(D) and k-count<=len(ND):
                S=sorted(rng.sample(D,count)+rng.sample(ND,k-count));expected=count<=k//2
                assert can_pair(n,S)[0]==expected
                cnt+=1;failures+=not expected
    if k%2==0:
        h=k//2; F,D=even_allowed(h)
        for j in sorted(F):
            T={j};L=even_layers(h,T)
            if n%3==0 and any(sum(a%3==0 for a in ll)>k//2 for ll in L):continue
            if not fixed(n,L):
                assert full(n,L);gains+=1
                print("three-prime fixed→variable gain",n,k,"slots",T,"multiples3",[sum(a%3==0 for a in ll) for ll in L])
                break
print("PASS",cnt,"arbitrary three-prime direction sets; negative tests",failures,"distinct moduli with actual-template gains",gains)
