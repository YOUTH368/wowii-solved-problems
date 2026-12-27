"""Independent exact finite corroboration of universal one-unit threshold."""
from itertools import combinations
from math import gcd
from random import Random
from collections import Counter
rng=Random(877815)
stats=Counter()
for k in range(1,251):
    n=4*k+1
    S=set(range(1,2*k+1))
    N={a for a in S if gcd(n,a)!=1}
    U=S-N
    phi=sum(gcd(n,a)==1 for a in range(n))
    threshold=3*k+k%2<=phi
    assert len(U)*2==phi and len(N)*2+phi==4*k
    assert threshold==(len(N)<=k//2)
    sets=[]
    if k<=7:sets=[set(X) for X in combinations(sorted(S),k)]
    else:
        for i in range(15):
            seq=list(S);rng.shuffle(seq)
            if i%3==1:seq.sort(key=lambda a:a not in N) # maximize nonunits
            elif i%3==2:seq.sort(key=lambda a:a in N) # maximize units
            sets.append(set(seq[:k]))
    for X in sets:
        nonunit=X&N;unit=X&U
        if len(nonunit)<=k//2:
            R=set(sorted(unit)[:k%2])
            B=set(sorted(unit-R)[:k//2])
            A=X-R-B
            assert len(R)==k%2 and len(B)==len(A)==k//2
            assert all(gcd(n,b)==1 for b in B|R)
            assert not A&B and A|B==X-R
            pairs=list(zip(sorted(A),sorted(B)))
            assert len({v for p in pairs for v in p})==k-k%2
            stats['groupable_subsets']+=1
        else:
            # Any oriented grouping with all units in B and R needs every
            # nonunit in A of size floor(k/2), a cardinality contradiction.
            assert len(nonunit)>k//2
            assert not threshold
            stats['nongroupable_subsets']+=1
        stats['subsets_checked']+=1
    if not threshold:
        A=set(sorted(N)[:k//2+1])
        X=A|set(sorted(S-A)[:k-len(A)])
        assert X<=S and len(X)==k and len(X&N)>k//2
        stats['explicit_universal_failure_witnesses']+=1
    stats['moduli_checked']+=1
print(dict(stats))
# Independent bounded two-prime classification (all moduli through 100000)
Nmax=100000
spf=list(range(Nmax+1))
for p in range(2,int(Nmax**0.5)+1):
  if spf[p]==p:
    for v in range(p*p,Nmax+1,p):
      if spf[v]==v:spf[v]=p
checks=Counter()
for n in range(5,Nmax+1,4):
    m=n;ps=[]
    while m>1:
        p=spf[m];ps.append(p)
        while m%p==0:m//=p
    if len(ps)>2 or min(ps)<5:continue
    phi=n
    for p in ps:phi=phi//p*(p-1)
    k=(n-1)//4
    expected=(len(ps)==1 or ps[0]>=7 or ps[1]>=17 or n==65)
    assert (phi>=3*k+k%2)==expected,(n,ps,phi,expected)
    checks['moduli']+=1;checks['threshold_true']+=int(expected);checks['threshold_false']+=int(not expected)
print('Two-prime classification',dict(checks))
