"""Independent finite checks of the weighted graph-level label-word reduction.

No Lean imported, integer flow not implemented; label-word enumeration and
actual vertex permutations are independent exact oracles for the paper theorem.
"""
import random,itertools
rng=random.Random(9102)

def raw_cost(adj,wt,order,B):
    total=0
    for i,v in enumerate(order):
        a=sum(adj[v][u] for u in order[:i])
        if a and not a%2 and (not B or any(adj[v][u] for u in order[i+1:])):
            total+=wt[v]
    return total

def signature(s,order,A,outside_labels):
    i=order.index(s)
    a=sum(A[s][u] for u in order[:i] if u in outside_labels)
    b=sum(A[s][u] for u in order[i+1:] if u in outside_labels)
    return a%2,a==0,b==0

def combine(x,y):
    return tuple((a^d,b and e,c and f) for (a,b,c),(d,e,f) in zip(x,y))

def local_table(adj,wt,cover,comp,orig_class,B):
    # Refine actual base classes by actual separator-neighbor masks only.
    classes={s:[s] for s in cover}
    for v in comp:
        key=(orig_class[v],tuple(adj[v][s] for s in cover))
        classes.setdefault(key,[]).append(v)
    labels=tuple(classes)
    idx={a:i for i,a in enumerate(labels)}
    mult=tuple(len(classes[a]) for a in labels)
    jcover=tuple(idx[s] for s in cover)
    joutside=set(range(len(labels)))-set(jcover)
    E=[[0]*len(labels) for _ in labels]
    for i,a in enumerate(labels):
        for j,b in enumerate(labels):
            if i!=j:E[i][j]=adj[classes[a][0]][classes[b][0]]
            elif mult[i]>1:E[i][j]=adj[classes[a][0]][classes[b][1]]
    pref=[]
    for a in labels:
        s=[0]
        for w in sorted(wt[v] for v in classes[a]):s.append(s[-1]+w)
        pref.append(s)
    words=set(itertools.permutations(itertools.chain.from_iterable([i]*m for i,m in enumerate(mult))))
    table={}
    for word in words:
        if tuple(i for i in word if i not in joutside)!=jcover:continue
        q=[0]*len(labels)
        for pos,u in enumerate(word):
            if u not in joutside:continue
            a=sum(E[u][v] for v in word[:pos])
            if a and not a%2 and (not B or any(E[u][v] for v in word[pos+1:])):
                q[u]+=1
        prof=tuple(signature(s,word,E,joutside) for s in jcover)
        score=sum(pref[u][q[u]] for u in joutside)
        table[prof]=min(score,table.get(prof,float('inf')))
    return table

def compressed(adj,wt,S,comps,orig_class,B):
    best=float('inf')
    for cover in itertools.permutations(S):
        init=[]
        for i,u in enumerate(cover):
            a=sum(adj[u][v] for v in cover[:i]); b=sum(adj[u][v] for v in cover[i+1:])
            init.append((a%2,a==0,b==0))
        dp={tuple(init):0}
        for comp in comps:
            tab=local_table(adj,wt,cover,comp,orig_class,B)
            dp2={}
            for p,c in dp.items():
                for pp,cc in tab.items():
                    z=combine(p,pp)
                    dp2[z]=min(c+cc,dp2.get(z,float('inf')))
            dp=dp2
        for p,c in dp.items():
            c+=sum(wt[v] for v,(a,empty,afterempty) in zip(cover,p)
                if a==0 and not empty and (not B or not afterempty))
            best=min(best,c)
    return best

def graph(n):
    k=rng.randint(0,min(n,2));S=list(range(k));comps=[];orig={}
    rest=list(range(k,n))
    while rest:
        size=rng.randint(1,len(rest));C,rest=rest[:size],rest[size:];comps.append(C)
        cl=[rng.randrange(1,min(len(C),3)+1) for _ in C]
        for v,c in zip(C,cl):orig[v]=(len(comps)-1,c)
    adj=[[0]*n for _ in range(n)]
    for u in S:
        for v in range(u+1,n):adj[u][v]=adj[v][u]=rng.randrange(2)
    for C in comps:
        base=sorted(set(orig[v] for v in C));E={}
        for i,a in enumerate(base):
            for b in base[i:]:E[a,b]=E[b,a]=rng.randrange(2)
        for i,u in enumerate(C):
            for v in C[i+1:]:adj[u][v]=adj[v][u]=E[orig[u],orig[v]]
    wt=[rng.randrange(0,100) if rng.random()<0.8 else rng.randrange(10**15) for _ in range(n)]
    return adj,wt,S,comps,orig

checks=0
for n in range(0,9):
    for trial in range(15 if n<8 else 5):
        adj,wt,S,comps,orig=graph(n)
        for B in [False,True]:
            a=min(raw_cost(adj,wt,p,B) for p in itertools.permutations(range(n)))
            b=compressed(adj,wt,S,comps,orig,B)
            assert a==b,(n,S,comps,orig,B,a,b)
            checks+=1
print("PASS",checks,"weighted graph objectives against all physical orders")
