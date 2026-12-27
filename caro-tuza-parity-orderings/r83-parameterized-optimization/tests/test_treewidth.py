import sys, random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'r83-root'))
import treewidth_parity as impl
from itertools import combinations, permutations
from collections import Counter

# Deliberately do not call the original check_order or subset brute.
def direct_cost(edges, order, typ):
    A={v:set() for v in order}
    for u,v in edges:
        A[u].add(v); A[v].add(u)
    prev=set(); score=0
    for v in order:
        early=len(A[v]&prev)
        late=len(A[v]-prev)
        score += early>0 and early%2==0 and (typ=='A' or late>0)
        prev.add(v)
    return score

def exact(n,edges):
    best=[n+1,n+1]
    for order in permutations(range(n)):
        for j,t in enumerate('AB'):
            best[j]=min(best[j],direct_cost(edges,order,t))
    return best

def validate(root,n,edges):
    all_nodes=[]; parent=[]; owns=[]
    def rec(node,p=None):
        i=len(all_nodes); all_nodes.append(node);parent.append(p)
        kids=[rec(c,i) for c in node.children]
        if node.kind=='leaf': assert not kids and not node.bag
        elif node.kind=='join':
            assert len(kids)==2 and all(all_nodes[j].bag==node.bag for j in kids)
        else:
            assert len(kids)==1
            child=all_nodes[kids[0]]
            if node.kind=='introduce': assert node.bag-child.bag=={node.arg} and child.bag<=node.bag
            elif node.kind=='forget': assert child.bag-node.bag=={node.arg} and node.bag<=child.bag
            elif node.kind=='edge':
                assert child.bag==node.bag and set(node.arg)<=node.bag
                owns.append(tuple(sorted(node.arg)))
            else: raise ValueError(node.kind)
        return i
    rec(root)
    assert root.bag==frozenset()
    assert Counter(owns)==Counter(map(lambda uv:tuple(sorted(uv)),edges))
    children=[[] for _ in all_nodes]
    for i,p in enumerate(parent):
        if p is not None:children[p].append(i)
    for v in range(n):
        inds={i for i,x in enumerate(all_nodes) if v in x.bag}; assert inds
        cur=[next(iter(inds))]; seen=set(cur)
        while cur:
            i=cur.pop()
            for j in children[i]+([parent[i]] if parent[i] is not None else []):
                if j in inds and j not in seen:seen.add(j);cur.append(j)
        assert seen==inds
    return max(map(lambda x:len(x.bag),all_nodes))-1

def custom(edges):
    # Join bag {0,1,2}, exclusive vertices 3,4 on left, 5,6 on right.
    # Introduce one bag-bag edge in each subtree, one above join.
    B=frozenset([0,1,2]); L=B|{3,4}; R=B|{5,6}
    left=impl.adjust(impl.leaf(),L);right=impl.adjust(impl.leaf(),R)
    above=[]
    for u,v in edges:
        if u in B and v in B:
            if (u,v)==(0,1): left=impl.edge(left,u,v)
            elif (u,v)==(0,2):right=impl.edge(right,u,v)
            else:above.append((u,v))
        elif u in L and v in L:left=impl.edge(left,u,v)
        elif u in R and v in R:right=impl.edge(right,u,v)
        else:raise ValueError((u,v))
    root=impl.join(impl.adjust(left,B),impl.adjust(right,B))
    for u,v in above:root=impl.edge(root,u,v)
    return impl.adjust(root,frozenset())
def check(n,edges,tree):
    w=validate(tree,n,edges)
    truths=exact(n,edges)
    for j,t in enumerate('AB'):
        c,o=impl.dp(tree,t)
        assert len(o)==n and set(o)==set(range(n))
        assert c==truths[j]==direct_cost(edges,o,t),(n,edges,t,c,o,truths)
    return w
rng=random.Random(991524)
count=0; joins=0; maxw=0
for n in range(1,5):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        E=[e for j,e in enumerate(pairs) if mask>>j&1]
        order=list(range(n));rng.shuffle(order)
        root,_=impl.nice_decomposition(n,E,order)
        maxw=max(maxw,check(n,E,root));count+=1
for n in range(5,8):
    pairs=list(combinations(range(n),2))
    for t in range(12):
        prob=(t+1)/13
        E=[e for e in pairs if rng.random()<prob]
        order=list(range(n));rng.shuffle(order)
        root,_=impl.nice_decomposition(n,E,order)
        maxw=max(maxw,check(n,E,root));count+=1
pairs=[e for e in combinations(range(7),2) if not (e[0] in {3,4} and e[1] in {5,6})]
for t in range(15):
    E=[e for e in pairs if rng.random()<(t+1)/16]
    maxw=max(maxw,check(7,E,custom(E)));count+=1;joins+=1
print(f'PASS {count} graph/decomposition pairs, {2*count} exact A/B optima and returned witnesses; {joins} explicit width-4 joins with independently assigned bag-edge ownership; maximum width {maxw}; direct full-permutation oracle and independent decomposition validation.')
