"""Independent finite-state exact reference against subset optimality.
Enumerates concrete legal transitions with multiplicity budgets, not ILP runtime.
"""
from itertools import permutations, product
from random import Random
from functools import lru_cache

def defect(earlier,later,b):
    return int(earlier > 0 and earlier%2==0 and (not b or later>0))

def reference(adj,b):
    n=len(adj); full=(1<<n)-1
    A=[sum((1<<u) for u in range(n) if adj[v][u]) for v in range(n)]
    costs=[0]*(full+1)
    for mask in range(1,full+1):
        costs[mask]=min(costs[mask^(1<<v)]+defect((A[v]&mask).bit_count(),(A[v]&(full^mask)).bit_count(),b) for v in range(n) if mask>>v&1)
    return costs[-1]

def sig(earlier,later):
    return (earlier%2, earlier==0, later==0)
def add_sig(u,v):
    return (u[0]^v[0],u[1] and v[1],u[2] and v[2])
def fold_sig(us,vs):
    return tuple(add_sig(u,v) for u,v in zip(us,vs))
def cost_sig(u,b):
    return int(u[0]==0 and not u[1] and (not b or not u[2]))

def component_table(adj, classes, coverorder,b):
    # all outside classes may be clique or independent; adjacency between classes uniform.
    k=len(coverorder); h=len(classes)
    lab=classes+[[v] for v in coverorder]
    limits=tuple(map(len,lab))
    def adjacent(i,j):
        if i==j:
            return len(lab[i])>=2 and adj[lab[i][0]][lab[i][1]]
        return adj[lab[i][0]][lab[j][0]]
    nb=[tuple(j for j in range(len(lab)) if adjacent(i,j)) for i in range(len(lab))]
    full=(1<<len(lab))-1
    initial=tuple((0,False,True) for _ in lab)
    # State follows the abstract trace transitions, allowing independently guessed final use.
    @lru_cache(None)
    def walk(counts, state, csz, sigs):
        if not any(counts):
            return {sigs:(0,())} if all(not f[2] for f in state) else {}
        best={}
        for a,rem in enumerate(counts):
            if not rem or not state[a][2]:
                continue
            if a>=h and a!=h+csz: continue
            next_counts=list(counts);next_counts[a]-=1
            for newlive in (False,True):
                nr=list(state)
                nr[a]=(state[a][0]^1,True,newlive)
                if a<h:
                    pre=(sum(state[j][0] for j in nb[a])%2,not any(state[j][1] for j in nb[a]),not any(nr[j][2] for j in nb[a]))
                    newcost=cost_sig(pre,b)
                    new_sigs=sigs
                else:
                    cols=tuple(j for j in nb[a] if j<h)
                    sc=(sum(state[j][0] for j in cols)%2,not any(state[j][1] for j in cols),not any(nr[j][2] for j in cols))
                    newcost=0;new_sigs=sigs+(sc,)
                for s,(c,w) in walk(tuple(next_counts),tuple(nr),csz+(a>=h),new_sigs).items():
                    if s not in best or c+newcost<best[s][0]:
                        best[s]=(c+newcost,(a,)+w)
        return best
    return walk(limits,initial,0,())

def algorithm(adj,cover,comps,b):
    k=len(cover)
    best=(len(adj)+1,None)
    for co in permutations(cover):
        # combine local tables with initial within-cover contribution
        sc=tuple(sig(sum(adj[v][u] for u in co[:i]),sum(adj[v][u] for u in co[i+1:])) for i,v in enumerate(co))
        tab={sc:(0,[])}
        for classes in comps:
            ct=component_table(adj,classes,co,b)
            nt={}
            for us,(c,ws) in tab.items():
                for vs,(d,word) in ct.items():
                    st=fold_sig(us,vs)
                    if st not in nt or c+d<nt[st][0]: nt[st]=(c+d,ws+[word])
            tab=nt
        for ss,(v,ws) in tab.items():
            val=v+sum(cost_sig(s,b) for s in ss)
            if val>=best[0]: continue
            gaps=[[] for _ in range(k+1)]
            for classes,w in zip(comps,ws):
                pools=[list(cl) for cl in classes]; gg=0
                for a in w:
                    if a<len(classes):
                        gaps[gg].append(pools[a].pop())
                    else:
                        gg+=1
            ww=[]
            for gg,g in enumerate(gaps):
                ww+=g
                if gg<k: ww.append(co[gg])
            best=val,ww
    return best

def validate(adj,b,result):
    v,w=result
    assert sorted(w)==list(range(len(adj)))
    assert v==sum(defect(sum(adj[x][u] for u in w[:i]),sum(adj[x][u] for u in w[i+1:]),b) for i,x in enumerate(w))

def instance(r):
    k=r.randrange(0,4)
    comps=[];p=k
    for c in range(r.randrange(0,4)):
        classes=[]
        for _ in range(r.randrange(1,4)):
            m=r.randrange(1,4)
            if p+m>9: break
            classes.append(list(range(p,p+m)));p+=m
        if classes: comps.append(classes)
    adj=[[False]*p for _ in range(p)]
    def edge(u,v,x):
        if u!=v: adj[u][v]=adj[v][u]=x
    for v in range(k):
        for u in range(v):edge(u,v,r.randrange(2))
    for classes in comps:
        for j,cl in enumerate(classes):
            for i in range(j+1):
                x=r.randrange(2)
                for u in cl:
                    for v in classes[i]:edge(u,v,x)
            for v in range(k):
                x=r.randrange(2)
                for u in cl:edge(u,v,x)
    return adj,list(range(k)),comps

def main():
    r=Random(41167)
    for i in range(140):
        a,s,c=instance(r)
        for b in (False,True):
            res=algorithm(a,s,c,b)
            validate(a,b,res)
            assert res[0]==reference(a,b), (a,s,c,b,res)
    print('280 exact graph optimization + witness tests PASS; independent automaton transition search, not ILP-runtime certification')
if __name__=='__main__':main()
