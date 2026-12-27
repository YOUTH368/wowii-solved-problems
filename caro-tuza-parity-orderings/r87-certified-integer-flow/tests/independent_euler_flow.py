"""Independent finite counterexample screen for directed Euler + augmented traces."""
from random import Random
from functools import lru_cache
from collections import Counter, defaultdict, deque
from itertools import product

def balances(edges,n,s,t):
    b=[0]*n
    for u,v in edges:b[u]+=1;b[v]-=1
    return b==[(u==s)-(u==t) for u in range(n)]

def connected(edges,n,s):
    G=[set() for _ in range(n)]
    for u,v in edges:G[u].add(v);G[v].add(u)
    visited={s};q=deque([s])
    while q:
        for v in G[q.popleft()]:
            if v not in visited:visited.add(v);q.append(v)
    return all(u in visited and v in visited for u,v in edges)

def brute(edges,s,t):
    @lru_cache(None)
    def go(v,used):
        if used==(1<<len(edges))-1:return v==t
        return any(go(z,used|1<<i) for i,(y,z) in enumerate(edges) if y==v and not (used>>i&1))
    return go(s,0)

def hierholzer(edges,s,t):
    out=defaultdict(list)
    for e,(u,v) in enumerate(edges):out[u].append((v,e))
    st=[(s,None)];rev=[]
    while st:
        v,e=st[-1]
        if out[v]:
            z,k=out[v].pop();st.append((z,k))
        else:
            st.pop()
            if e is not None:rev.append(e)
    walk=rev[::-1]
    assert sorted(walk)==list(range(len(edges)))
    cur=s
    for i in walk:
        u,v=edges[i];assert u==cur;cur=v
    assert cur==t
    return walk

def mask_counts(word,H,cover,B):
    q=[];c=0
    for i,a in enumerate(word):
        before=sum(H[a][b] for b in word[:i]);after=sum(H[a][b] for b in word[i+1:])
        if a in cover:
            before=sum(H[a][b] for b in word[:i] if b not in cover)
            after=sum(H[a][b] for b in word[i+1:] if b not in cover)
            q.append((a,(before%2,before==0,after==0)))
        else:c+=int(before>0 and before%2==0 and (not B or after>0))
    return q,c

def augmented(word,n,H,cover,B):
    past=[0]*n;future=Counter(word);idx=0
    def state():return tuple((past[a]%2,past[a]>0,future[a]>0)for a in range(n)),idx
    start=state();edges=[];profile=[];charge=0
    for i,a in enumerate(word):
        src=state()
        if a in cover:
            b=sum(H[a][u]*past[u] for u in range(n)if u not in cover)
            l=sum(H[a][u]*future[u] for u in range(n)if u not in cover)
            profile.append((a,(b%2,b==0,l==0)));idx+=1
            cost=0
        else:
            b=sum(H[a][u]*past[u] for u in range(n))
            l=sum(H[a][u]*(future[u]-(u==a)) for u in range(n))
            cost=int(b>0 and b%2==0 and (not B or l>0))
        future[a]-=1;past[a]+=1;dst=state()
        edges.append((src,dst,a,cost))
        charge+=cost
    return start,state(),edges,profile,charge

r=Random(87723);true=0
for _ in range(10000):
 n=r.randrange(1,6);es=[(r.randrange(n),r.randrange(n))for _ in range(r.randrange(10))]
 s=r.randrange(n);t=r.randrange(n)
 h=balances(es,n,s,t) and connected(es,n,s)
 assert h==brute(es,s,t)
 if h:
    true+=1;hierholzer(es,s,t)
print('10000 independent directed multigraph tests PASS; exact exhaustive walk existence vs balance+connectivity, valid reconstructed walk cases',true)
for _ in range(1000):
    n=r.randrange(1,7);cover=set(range(r.randrange(n+1)));word=list(cover)
    for a in range(n):
        if a not in cover:word.extend([a]*r.randrange(5))
    r.shuffle(word)
    H=[[r.randrange(2)for _ in range(n)]for _ in range(n)]
    for B in (False,True):
        s,t,es,prof,cost=augmented(word,n,H,cover,B)
        assert (prof,cost)==mask_counts(word,H,cover,B)
        r.shuffle(es)
        vs=set([s,t]+[q for e in es for q in e[:2]])
        ids={v:i for i,v in enumerate(vs)}
        ed=[(ids[u],ids[v])for u,v,_,_ in es]
        w=hierholzer(ed,ids[s],ids[t])
        w2=[es[i][2]for i in w]
        assert Counter(w2)==Counter(word)
        p2,c2=mask_counts(w2,H,cover,B)
        assert p2==prof and c2==cost==sum(es[i][3]for i in w)
print('2000 actual augmented-word traces PASS: shuffled parallel occurrences reconstructed through Euler, exact emitted multiplicities, prescribed cover profile and outside cost preserved.')
