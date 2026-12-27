"""Independent finite actual graph checks for full component masks."""
import runpy,random,sys,contextlib,io
from pathlib import Path
from math import gcd
from collections import Counter
from direct_odd_grid import actual_pair,edges
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
D=runpy.run_path(str(Path(__file__).with_name('test-components.py')))
B.stats=Counter()
def partition(n,L):
    assert len(L)%2==0
    P=list(zip(L[::2],L[1::2]))
    assert all(gcd(n,gcd(a,b))==1 for a,b in P)
    return [],P

def two_cycles(n,a,b):
    a,b=sorted((a,b))
    C,D=map(edges,actual_pair(n,a,b,True))
    B.stats['pair_blocks']+=1
    B.stats['both_nonunit']+=int(gcd(n,a)>1 and gcd(n,b)>1)
    return C,D
B.partition=partition;B.two_cycles=two_cycles
rng=random.Random(105)
# Include first DD and DZ, plus mixed examples and later h.
hs={4,7,10,13,16,19,22,25,28,31,34,40,46}
for h in range(2,80):
    f,d,b,g,e=D['data'](h)
    if any(len(P)==2 for C,P,en in g):hs.add(h);break
for h in range(2,80):
    f,d,b,g,e=D['data'](h)
    if any(len(P)==1 and not en for C,P,en in g):hs.add(h);break
allDD=allDZ=0
for h in sorted(hs):
    free,deps,bad,groups,exp=D['data'](h)
    n=8*h+1
    choices=[]
    for mode in (0,1,2):
        S=set()
        for C,P,en in groups:
            if en and (mode==0 or (mode==1 and len(P)>0) or (mode==2 and rng.randrange(2))):S|=C|P
            elif mode in (0,1):S|=P
            elif mode==2:S|={p for p in P if rng.randrange(2)}
        choices.append(S)
    for S in {tuple(sorted(s)) for s in choices}:
        S=set(S);assert D['valid'](S,free,deps,bad)
        first={h+j+1 for j in S if j<h};second={2*h-j for j in S if j>=h}
        C,keys=B.key(n,h,first,second)
        assert B.factor_graph(n,C,keys)
        allDD+=sum(len(P)==2 and bool(S&C) for C,P,en in groups)
        allDZ+=sum(len(P)==1 and not en and bool(S&P) for C,P,en in groups)
        print('PASS complete component EPG',n,'switches',len(S),'dependent',len(S&deps.keys()),flush=True)
assert allDD>0 and allDZ>0
print(dict(B.stats),'activated DD',allDD,'independent DZ leaves',allDZ,flush=True)
