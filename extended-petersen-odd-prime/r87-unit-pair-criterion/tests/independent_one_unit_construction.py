"""Finite implementation of BFM row-expansion proof for one unit generator
and odd modulus. External algorithm, not a new theorem or Lean proof.
"""
from math import gcd
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    from independent_two_orbit_test import E,orbit,is_ham

def construct(n,a,b):
    if gcd(n,b)!=1:
        a,b=b,a
    assert gcd(n,b)==1 and n%2==1 and a!=b and a!=n-b
    alpha=gcd(n,a);m=n//alpha
    c=((b*pow(a//alpha,-1,m))%m)
    # alpha*b=c*a mod n, base b-shift c has gcd(c,m)=1
    assert (alpha*b-c*a)%n==0 and gcd(c,m)==1 and m>=3
    # edges labeled by type + natural orientation origin (i,j) to distinguish base parallel edges.
    A={(0,0,j) for j in range(m)};B={(1,0,j) for j in range(m)}
    H1=A.copy();H2=B.copy()
    if c in (1,m-1):
        # Parallel same-endpoint base edges; exchange a single parallel pair.
        ea=(0,0,0 if c==1 else m-1); eb=(1,0,0)
        H1.remove(ea);H2.add(ea)
        H2.remove(eb);H1.add(eb)
    else:
        aa={(0,0,0),(0,0,(-c)%m)}
        bb={(1,0,(-c)%m),(1,0,(1-c)%m)}
        assert len(aa)==len(bb)==2
        H1=(A-aa)|bb;H2=(B-bb)|aa
    def endpoints(a,e):
        typ,i,j=e
        if typ==0:return ((i,j),(i,(j+1)%m))
        if i<a-1:return ((i,j),(i+1,j))
        return ((i,j),(0,(j+c)%m))
    def valid(a,H):
        # labeled edges, count and actual connectivity/degree; at base parallels are permitted
        if len(H)!=a*m:return False
        adj={(i,j):[] for i in range(a) for j in range(m)}
        for e in H:
            u,v=endpoints(a,e)
            if u==v:return False
            adj[u].append(v);adj[v].append(u)
        if any(len(v)!=2 for v in adj.values()):return False
        seen={(0,0)};Q=[(0,0)]
        while Q:
            for x in adj[Q.pop()]:
                if x not in seen:seen.add(x);Q.append(x)
        return len(seen)==a*m
    def partition_valid(a,H1,H2):
        assert valid(a,H1) and valid(a,H2) and not H1&H2
        assert H1|H2=={(typ,i,j) for typ in (0,1) for i in range(a) for j in range(m)}
    partition_valid(1,H1,H2)
    size=1
    while size<alpha:
        nextcycles=[]
        for H in (H1,H2):
            js=sorted(j for typ,i,j in H if typ==1 and i==size-1)
            assert js
            out=H-{(1,size-1,j) for j in js}
            for j,jnext in zip(js,js[1:]+[js[0]+m]):
                # Replace former wrap B-edge by two-row interval path.
                out|={(1,size-1,j),(1,size+1,j)}
                out.add((1,size,(jnext-1)%m))
                for ell in range(j,jnext-1):
                    out.add((0,size,ell%m));out.add((0,size+1,ell%m))
            nextcycles.append(out)
        size+=2
        H1,H2=nextcycles
        partition_valid(size,H1,H2)
    def residue(v):i,j=v;return(i*b+j*a)%n
    assert len({residue((i,j)) for i in range(alpha) for j in range(m)})==n
    C={E(*(residue(v) for v in endpoints(alpha,e))) for e in H1}
    D={E(*(residue(v) for v in endpoints(alpha,e))) for e in H2}
    assert is_ham(n,C) and is_ham(n,D) and not C&D and C|D==orbit(n,a)|orbit(n,b)
    return C,D

if __name__=='__main__':
    tested=0
    for n in (25,49,65,77,85,125):
      for a in range(1,(n+1)//2):
       for b in range(a+1,(n+1)//2):
        if gcd(n,b)==1 or gcd(n,a)==1:
            construct(n,a,b);tested+=1
    print('All one-unit pair examples pass:',tested)
