"""Actual full graph factor checks, direct known BFM lifting, not a Lean proof."""
import sys,contextlib,io
from math import gcd
from collections import Counter
from itertools import product
from direct_odd_grid import actual_pair,edges
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
# Use earlier exact signed key formulas without running their old test loops.
def oddkey(n,k,sw):
    isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
    f=[]
    for t in range(2*k):
        if isA:
            if t==2*k-1:w=k+2*r-2
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j if j<r else j+1;w=j-1+2*i if i in sw else n+j-2*i
        else:
            if t==2*k-3:w=k-1
            elif t==2*k-2:w=k+1
            elif t==2*k-1:w=k+2*r
            elif t%2==0:w=t//2
            else:j=(t+1)//2;i=j+1 if j+1<r else j+2;w=j-1+2*i if i in sw else n+j-2*i
        f.append(w%n)
    assert len(set(f))==2*k
    keys=[{},{}]
    for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):
        keys[i%2][B.folded(n,u,v)]=B.E(u,v)
    return set(f),keys
B.stats=Counter()

# All rank blocks are aligned from the high end; rank1 singleton iff k odd.
def partition(n,L):
    k=(n-1)//4
    byrank={(a+1)//2:a for a in L}
    assert len(byrank)==k and set(byrank)==set(range(1,k+1))
    R=[byrank[1]] if k%2 else []
    P=[(byrank[k-2*j-1],byrank[k-2*j]) for j in range(k//2)]
    assert all(1<=abs(a-b)<=3 and gcd(n,gcd(a,b))==1 for a,b in P)
    assert all(gcd(n,a)==1 for a in R)
    return R,P

def two_cycles(n,a,b):
    a,b=sorted((a,b));C,D=map(edges,actual_pair(n,a,b,True))
    B.stats['pair_blocks']+=1
    if gcd(n,a)>1 and gcd(n,b)>1:B.stats['both_nonunit']+=1
    return C,D
B.partition=partition;B.two_cycles=two_cycles
import random
Rng=random.Random(102)
def allowed_masks(k):
    n=4*k+1; B=k//16
    blocks=[(k-2*j-1,k-2*j) for j in range(B)]
    bad=[j for j,(a,b) in enumerate(blocks) if n%3==0 and a%3==2]
    assert len(bad)==((B+1)//3 if n%3==0 else 0)
    options=[]
    for j,(a,b) in enumerate(blocks):
        options.append([set(),{a,b}] if j in bad else [set(),{a},{b},{a,b}])
    return blocks,bad,options
for k in range(32,2048):
    n=4*k+1; blocks,bad,options=allowed_masks(k)
    for b in (0,1):
        for j,(i,i2) in enumerate(blocks):
            for low,high in product((0,1),repeat=2):
                a=2*i-(1-(b^low)); z=2*i2-(1-(b^high))
                if low==high or j not in bad: assert gcd(n,gcd(a,z))==1
    if k<96:
        masks={tuple(sorted(set().union(*seq))) for seq in product(*options)}
        assert len(masks)==2**(2*len(blocks)-len(bad))
print('PASS mixed arithmetic 2016 moduli, exhaustive small masks',flush=True)
for n in (129,145,165,285,385,945):
    k=(n-1)//4; blocks,bad,options=allowed_masks(k)
    # all-low in good blocks and full bad blocks, plus default and deterministic sample
    selections=[set(),set().union(*(opts[1] for opts in options)),
                set().union(*(Rng.choice(opts) for opts in options))]
    for sw in {tuple(sorted(T)) for T in selections}:
        sw=set(sw)
        if k%2==0:C,keys=B.key(n,k//2,sw,set())
        else:C,keys=oddkey(n,k,sw)
        assert set(keys[0])=={2*i if i in sw else 2*i-1 for i in range(1,k+1)}
        assert set(keys[1])=={2*i-1 if i in sw else 2*i for i in range(1,k+1)}
        assert B.factor_graph(n,C,keys)
        print('PASS mixed EPG',n,'k',k,'bad',len(bad),'switches',len(sw),'mixed blocks',
          sum((a in sw)!=(b in sw) for a,b in blocks),'factors',2*k+1,flush=True)
print(dict(B.stats),flush=True)
