"""Finite actual slot checks independent of Lean; no novelty or asymptotic claims."""
from math import gcd
from itertools import product
import contextlib,io,random
from collections import Counter
from direct_odd_grid import actual_pair,edges
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
rng=random.Random(103)
def choice(h):
    first=set(); second=set()
    for i in range(2,h+1):
        if 2*h+2<3*i and rng.randrange(2):second.add(i)
    for i in range(h+1,2*h+1):
        if (4*h+1<=3*i or 3*i-3*h in second) and rng.randrange(2):first.add(i)
    return first|second
def ranks(h):return list(range(h+1,2*h+1))+list(range(h,0,-1))
def slots(h,T,b):
    A=[]
    for j,i in enumerate(ranks(h)):
        even=2*i if j<h else 2*h if j==2*h-1 else 2*i-2
        A.append(even if bool(b)!=(i in T) else 2*i-1)
    return A
def compatible(h,T):
    n=8*h+1
    return n%3 or all((a in T)==(b in T) for l,(a,b) in enumerate(zip(ranks(h)[::2],ranks(h)[1::2])) if l%3==0 and l<h-1)
def actually_compatible(h,T):
    return all(gcd(8*h+1,gcd(a,b))==1 for side in (0,1) for a,b in zip(slots(h,T,side)[::2],slots(h,T,side)[1::2]))
c=0
for h in range(2,300):
    A=list(range(h//3,h//3+h));R=ranks(h)
    samples=[set(),set(R[j] for j in A)]
    if h<12:samples += [set(R[j] for j,b in zip(A,seq) if b) for seq in product((0,1),repeat=h)]
    samples += [choice(h) for _ in range(40)]
    for T in samples:
        assert bool(compatible(h,T)) == actually_compatible(h,T),(h,T)
        c+=1
print("PASS exact slot compatibility",c,"patterns",flush=True)
B.stats=Counter()
def partition(n,L):
    P=list(zip(L[::2],L[1::2]))
    assert len(P)*2==len(L) and all(gcd(n,gcd(a,b))==1 for a,b in P)
    return [],P
def two_cycles(n,a,b):
    a,b=sorted((a,b));C,D=map(edges,actual_pair(n,a,b,True))
    B.stats['pair_blocks']+=1
    if gcd(n,a)>1 and gcd(n,b)>1:B.stats['both_nonunit']+=1
    return C,D
B.partition=partition;B.two_cycles=two_cycles
for h in (4,6,7,10,13,15,20,24,40,65):
    n=8*h+1
    for _ in range(3):
        T=choice(h)
        if n%3==0:
            R=ranks(h)
            for l in range(h-1):
                if l%3==0 and ((R[2*l] in T)!=(R[2*l+1] in T)):
                    # turn off both in a bad pair; maintain all dependent implications
                    T.discard(R[2*l]);T.discard(R[2*l+1])
            # remove violating dependent upper switches; removing switches can
            # affect paired equality, so repeat until stable.
            while True:
                old=T.copy()
                T={i for i in T if i<=h or 4*h+1<=3*i or 3*i-3*h in T}
                for l in range(h-1):
                    if l%3==0 and ((R[2*l] in T)!=(R[2*l+1] in T)):
                        T.discard(R[2*l]);T.discard(R[2*l+1])
                if old==T:break
        C,keys=B.key(n,h,{i for i in T if i>h},{i for i in T if i<=h})
        assert list(keys[0])==slots(h,T,0)
        assert list(keys[1])==slots(h,T,1)
        assert B.factor_graph(n,C,keys)
        print("PASS dependent EPG",n,"switches",len(T),"lower",sum(i<=h for i in T),flush=True)
print(dict(B.stats),flush=True)
