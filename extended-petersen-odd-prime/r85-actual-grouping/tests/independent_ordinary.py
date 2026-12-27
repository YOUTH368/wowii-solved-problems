"""Independent checks of ordinary arithmetic criterion and complete support grouping."""
from random import Random
from itertools import combinations
from collections import Counter
rng=Random(429010)
stats=Counter()
for P in ((),(5,),(7,11),(5,7,11),(5,7,11,17),(5,7,13,17),(7,11,13,17),(11,13,17,19,23,29)):
    for k in (1,2,3,5,8,17,32,63,128,257):
        l=2*k
        hi=sum(l//p for p in P)
        cap={p:l//p+sum(l//(q*r) for q,r in combinations([q for q in P if q!=p],2)) for p in P}
        if not(hi<k and all(2*v<k for v in cap.values())):
            continue
        full={a:frozenset(p for p in P if a%p==0) for a in range(1,l+1)}
        for mode in range(10):
            seq=list(full)
            rng.shuffle(seq)
            if mode%5==1:seq.sort(key=lambda a:-len(full[a]))
            if mode%5==2:seq.sort(key=lambda a:len(full[a]))
            if mode%5==3 and P:seq.sort(key=lambda a:P[0] not in full[a])
            if mode%5==4 and P:seq.sort(key=lambda a:P[-1] not in full[a])
            X=set(seq[:k])
            assert sum(len(full[a]) for a in X)<=hi
            U={a for a in X if not full[a]}
            M={a for a in X if len(full[a])>=2}
            eps=k%2
            assert len(U)>=len(M)+1
            assert all(len(M)+sum(full[a]=={p} for a in X)<=cap[p] for p in P)
            R=set(sorted(U)[:eps])
            V=set(sorted(U-R)[:len(M)])
            Z=X-(M|R|V)
            assert all(len(full[a])<=1 for a in Z)
            h=len(Z)//2
            assert len(Z)%2==0
            assert all(sum(p in full[a] for a in Z)<=h for p in P)
            order=sorted(Z,key=lambda a:(2*min(full[a]) if full[a] else 2*a+1,a))
            pairs=list(zip(sorted(M),sorted(V)))+list(zip(order[:h],order[h:]))
            paired=[v for ab in pairs for v in ab]
            assert len(set(paired))==len(paired) and set(paired)==X-R
            assert all(not full[a]&full[b] for a,b in pairs)
            stats['sets']+=1;stats['pairs']+=len(pairs);stats['reserves']+=len(R)
print(dict(stats))
