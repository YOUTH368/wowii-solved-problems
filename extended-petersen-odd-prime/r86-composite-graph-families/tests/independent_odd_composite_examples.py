"""Actual odd-k, composite-order example with a reserved coprime length.
Finite demonstration using external BFM row-expansion algorithm for one-unit
pairs, not a general Lean proof.
"""
from math import gcd
from random import Random
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as base
    from independent_one_unit_construction import construct
from collections import Counter
base.stats=Counter()
base.cache={}

def all_nonunits_to_units(n,L):
    N=sorted(a for a in L if gcd(n,a)!=1);U=sorted(a for a in L if gcd(n,a)==1)
    eps=len(L)%2
    assert len(U)>=len(N)+eps  # true here n=77, max 8 nonunit lengths, k=19
    R=U[:eps];pairs=list(zip(N,U[eps:eps+len(N)]))
    left=U[eps+len(N):];h=len(left)//2
    assert len(left)%2==0
    pairs+=list(zip(left[:h],left[h:]))
    assert {x for p in pairs for x in p}==set(L)-set(R)
    return R,pairs

def two_cycles(n,a,b):
    key=(n,min(a,b),max(a,b))
    if key not in base.cache:
        base.cache[key]=construct(n,a,b)
        base.stats['pair_blocks']+=1
    return base.cache[key]
base.partition=all_nonunits_to_units
base.two_cycles=two_cycles

def odd_key(n,k,swap):
    assert k%4==3
    r=3*(k+1)//4
    ordinary=[i for i in range(1,k+1) if i!=r]
    middle=(5*k-1)//2
    allowed={i for j,i in enumerate(ordinary,1) if 3*i>=k+5 and j-1+2*i!=middle}
    assert swap<=allowed
    steps=[]
    for i in ordinary:
        pair=[-(2*i-1),2*i]
        if i in swap:pair.reverse()
        steps+=pair
    steps += [2*r-1,2*r]
    seq=[0]
    for d in steps:seq.append((seq[-1]+d)%n)
    assert len(steps)==2*k and seq[-1]==0 and len(set(seq[:-1]))==2*k
    keys=[{},{}]
    for i,(a,b) in enumerate(zip(seq,seq[1:])):
        d=base.folded(n,a,b)
        keys[i%2][d]=base.E(a,b)
    assert len(keys[0])==len(keys[1])==k and set(keys[0])|set(keys[1])==set(range(1,2*k+1))
    return set(seq[:-1]),keys

n=77;k=19;r=3*(k+1)//4;mid=(5*k-1)//2
allowed={i for j,i in enumerate([i for i in range(1,k+1) if i!=r],1) if 3*i>=k+5 and j-1+2*i!=mid}
rng=Random(18771)
patterns=[set(),allowed]+[{i for i in allowed if rng.randrange(2)} for _ in range(6)]
for pattern in patterns:
    common,keys=odd_key(n,k,pattern)
    assert base.factor_graph(n,common,keys)
    print('PASS',n,k,sorted(pattern),'reserve lengths',[all_nonunits_to_units(n,L)[0] for L in keys])
print(dict(base.stats))
