"""Exact Type-A/B defect DP over nice tree decompositions; exploratory verifier."""
from dataclasses import dataclass
from itertools import permutations
from functools import lru_cache
import random

@dataclass(frozen=True)
class Node:
    kind: str
    bag: frozenset
    children: tuple=()
    arg: object=None

# state 0 = zero, 1 = positive odd, 2 = positive even (indegree)
def combine(a,b):
    if not a: return b
    if not b: return a
    return 1 if (a==1) != (b==1) else 2

def defect(typ,code,out): return int(code==2 and (typ=='A' or out))

def merge_orders(o1,o2,bag):
    """Merge orders agreeing on bag; disjoint outside bag."""
    assert tuple(v for v in o1 if v in bag)==tuple(v for v in o2 if v in bag)==bag
    a,b=list(o1),list(o2); i=j=0; result=[]
    for v in bag:
        x=a.index(v,i);y=b.index(v,j);result.extend(a[i:x]);result.extend(b[j:y]);result.append(v);i=x+1;j=y+1
    result.extend(a[i:]);result.extend(b[j:]);return tuple(result)

def dp(root,typ='A'):
    @lru_cache(None)
    def solve(node):
        # key: (relative order of bag, per-vertex (in-state,out-flag) aligned with order)
        ans={}
        def put(pi,q,c,o):
            key=(pi,q)
            if key not in ans or c<ans[key][0]:ans[key]=(c,o)
        if node.kind=='leaf':return {((),()):(0,())}
        if node.kind=='join':
            A,B=map(solve,node.children); group={}
            for (pi,q),res in B.items():group.setdefault(pi,[]).append((q,res))
            for (pi,a),(c,o) in A.items():
                for b,(d,p) in group.get(pi,[]):
                    q=tuple((combine(x,y),u or v) for (x,u),(y,v) in zip(a,b))
                    put(pi,q,c+d,merge_orders(o,p,pi))
        else:
            for (pi,q),(c,o) in solve(node.children[0]).items():
                if node.kind=='introduce':
                    v=node.arg
                    for k in range(len(pi)+1):
                        p=pi[:k]+(v,)+pi[k:]; r=q[:k]+((0,False),)+q[k:]
                        idx=o.index(pi[k]) if k<len(pi) else len(o)
                        put(p,r,c,o[:idx]+(v,)+o[idx:])
                elif node.kind=='forget':
                    k=pi.index(node.arg); x,y=q[k]
                    put(pi[:k]+pi[k+1:],q[:k]+q[k+1:],c+defect(typ,x,y),o)
                elif node.kind=='edge':
                    u,v=node.arg;i,j=pi.index(u),pi.index(v);i,j=min(i,j),max(i,j)
                    r=list(q);r[i]=(r[i][0],True);r[j]=(combine(r[j][0],1),r[j][1]);put(pi,tuple(r),c,o)
        return ans
    assert root.bag==frozenset()
    return solve(root)[((),())]

def leaf(): return Node('leaf',frozenset())
def intro(c,v): return Node('introduce',c.bag|{v},(c,),v)
def forget(c,v): return Node('forget',c.bag-{v},(c,),v)
def edge(c,u,v): assert u in c.bag and v in c.bag;return Node('edge',c.bag,(c,),(u,v))
def join(a,b): assert a.bag==b.bag;return Node('join',a.bag,(a,b))
def adjust(c,B):
    for v in sorted(c.bag-B):c=forget(c,v)
    for v in sorted(B-c.bag):c=intro(c,v)
    return c

def nice_decomposition(n,edges,elim):
    """Make nice decomposition from any vertex elimination order (fill as needed)."""
    adj=[set() for _ in range(n)]
    for u,v in edges:adj[u].add(v);adj[v].add(u)
    pos={v:i for i,v in enumerate(elim)};bags={};kids={v:[] for v in range(n)};roots=[];owned={v:[] for v in range(n)}
    for u,v in edges:owned[min((u,v),key=pos.get)].append((u,v))
    for v in elim:
        ns=sorted((u for u in adj[v] if pos[u]>pos[v]),key=pos.get);bags[v]=frozenset([v,*ns])
        if ns:kids[ns[0]].append(v)
        else:roots.append(v)
        for i,u in enumerate(ns):
            for w in ns[i+1:]:adj[u].add(w);adj[w].add(u)
    def rec(v):
        B=bags[v];c=adjust(leaf(),B)
        for u in kids[v]: c=join(c,adjust(rec(u),B))
        for u,w in owned[v]:c=edge(c,u,w)
        return c
    c=leaf()
    for v in roots:c=join(c,adjust(rec(v),frozenset()))
    return c,max(len(b) for b in bags.values())-1

def check_order(n,edges,o,typ):
    assert len(o)==n and set(o)==set(range(n)); pos={v:i for i,v in enumerate(o)}
    counts=[[0,0] for v in range(n)]
    for u,v in edges:
        if pos[u]>pos[v]:u,v=v,u
        counts[u][1]+=1;counts[v][0]+=1
    return sum(d!=0 and d%2==0 and (typ=='A' or out>0) for d,out in counts)

def brute(n,edges,typ):
    adj=[0]*n
    for u,v in edges:adj[u]|=1<<v;adj[v]|=1<<u
    @lru_cache(None)
    def f(P):
        if P==(1<<n)-1:return 0
        return min(f(P|1<<i)+int((adj[i]&P).bit_count()>0 and ((adj[i]&P).bit_count()%2)==0 and (typ=='A' or bool(adj[i]&~P))) for i in range(n) if not P>>i&1)
    return f(0)

if __name__=='__main__':
    rnd=random.Random(3183);trials=0;maxwidth=0
    # Every graph on at most 5 vertices, plus random bounded-width graphs of larger size.
    for n in range(1,6):
        ordered=[(i,j) for i in range(n) for j in range(i+1,n)]
        for mask in range(1<<len(ordered)):
            E=[e for j,e in enumerate(ordered) if mask>>j&1];order=list(range(n));rnd.shuffle(order);root,w=nice_decomposition(n,E,order);maxwidth=max(w,maxwidth)
            for typ in 'AB':
                c,o=dp(root,typ);assert c==brute(n,E,typ)==check_order(n,E,o,typ),(n,E,typ,c,o)
            trials+=1
    for _ in range(300):
        n=rnd.randrange(6,13);E=set();cliques=[tuple(range(3))]
        for i in range(3):
            for j in range(i+1,3):E.add((i,j))
        for v in range(3,n):
            a=rnd.choice(cliques)
            for u in a:E.add((u,v))
            for i in range(3):cliques.append(tuple(sorted(a[:i]+a[i+1:]+(v,))))
        E=[e for e in E if rnd.random()<0.75];root,w=nice_decomposition(n,E,list(range(n-1,-1,-1)));assert w<=3;maxwidth=max(w,maxwidth)
        for typ in 'AB':
            c,o=dp(root,typ);assert c==brute(n,E,typ)==check_order(n,E,o,typ),(n,E,typ,c,o)
        trials+=1
    print('PASS',trials,'graphs; both A/B minimum defects and reconstructed orders checked against independent subset DP; max width',maxwidth)
