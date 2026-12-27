"""Independent finite support-count tests of actual exceptional selection."""
from random import Random
from collections import Counter
from math import gcd
from itertools import product
rng=Random(20984)
checks=0
for t in (1,5,13):
    n=5005*t
    k=(n-1)//4
    assert 4*k+1==n
    classes={}
    for a in range(1,2*k+1):
        s=tuple(p for p in (5,7,11,13) if a%p==0)
        classes.setdefault(s,[]).append(a)
    counts={s:len(v) for s,v in classes.items()}
    for mode in range(6):
        for _ in range(100):
            # fill classes in randomized priority; choose bias towards weight,
            # or omit chosen complementary pool before selecting others
            ss=list(classes)
            rng.shuffle(ss)
            if mode==1: ss.sort(key=lambda s:-len(s))
            elif mode==2: ss.sort(key=lambda s:len(s))
            elif mode==3: ss.sort(key=lambda s:(s==(5,7),-len(s)))
            elif mode==4: ss.sort(key=lambda s:(s==(11,13),-len(s)))
            elif mode==5: ss.sort(key=lambda s:-(len(s)%2))
            need=k
            cuts={}
            for s in ss:
                size=min(need,counts[s])
                cuts[s]=size
                need-=size
            assert need==0
            N=sum(v for s,v in cuts.items() if s)
            M=sum(v for s,v in cuts.items() if len(s)>=2)
            for eps in (0,1):
                r=(max(N+M+eps-k,0)+1)//2
                assert N<k and r<=cuts[(5,7)] and r<=cuts[(11,13)]
                # Actual selected representatives in the desired two pools remain coprime, since
                # t here has no extra prime divisors.
                assert all(gcd(n,gcd(a,b))==1 for a,b in zip(classes[(5,7)][:r],classes[(11,13)][:r]))
                checks+=1
    print(t,'cumulative checks',checks)
