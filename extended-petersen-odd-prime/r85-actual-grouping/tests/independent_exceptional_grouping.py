"""Independent end-to-end exceptional residue grouping checks (not formal proof)."""
from math import gcd
from random import Random
from collections import Counter
rng=Random(9298123)
out=Counter()
P=(5,7,11,13)
for t in (1,5,13):
    n=5005*t
    k=(n-1)//4
    eps=k%2
    assert 4*k+1==n
    full={a:frozenset(p for p in P if a%p==0) for a in range(1,2*k+1)}
    classes={}
    for a,p in full.items(): classes.setdefault(p,[]).append(a)
    # Actual sets, not compressed supports: uniform random as well as adversarial class fills.
    for j in range(80):
        mode=j%8
        if mode==0:
            X=set(rng.sample(list(full),k))
        else:
            keys=list(classes)
            rng.shuffle(keys)
            if mode==1: keys.sort(key=lambda p:-len(p))
            elif mode==2: keys.sort(key=lambda p:len(p))
            elif mode==3: keys.sort(key=lambda p:(p=={5,7},-len(p)))
            elif mode==4: keys.sort(key=lambda p:(p=={11,13},-len(p)))
            elif mode==5: keys.sort(key=lambda p:-(len(p)%2))
            elif mode==6: keys.sort(key=lambda p:5 not in p)
            elif mode==7: keys.sort(key=lambda p:13 not in p)
            X=set()
            for p in keys:
                v=classes[p]
                X.update(rng.sample(v,min(k-len(X),len(v))))
                if len(X)==k:break
        assert len(X)==k
        U={a for a in X if not full[a]}
        M0={a for a in X if len(full[a])>=2}
        r=(max(len(M0)-len(U)+eps,0)+1)//2
        A=set(sorted(a for a in X if full[a]=={5,7})[:r])
        B=set(sorted(a for a in X if full[a]=={11,13})[:r])
        assert len(A)==len(B)==r
        assert len(U)>=eps
        R=set(sorted(U)[:eps])
        M=M0-(A|B)
        V=set(sorted(U-R)[:len(M)])
        assert len(M)==len(V)
        Z=X-(A|B|R|M|V)
        assert len(Z)%2==0 and all(len(full[a])<=1 for a in Z)
        h=len(Z)//2
        assert all(sum(p in full[a] for a in Z)<=h for p in P)
        seq=sorted(Z,key=lambda a:(2*min(full[a]) if full[a] else 2*a+1,a))
        pairs=list(zip(sorted(A),sorted(B)))+list(zip(sorted(M),sorted(V)))+list(zip(seq[:h],seq[h:]))
        assert len(pairs)==(k-eps)//2 and len(R)==eps
        paired=[v for ab in pairs for v in ab]
        assert len(set(paired))==len(paired) and set(paired)==X-R
        assert all(gcd(n,a)==1 for a in R)
        assert all(gcd(n,gcd(a,b))==1 for a,b in pairs)
        out['sets']+=1
        out['pairs']+=len(pairs)
        out['nonzero_repairs']+=int(r>0)
        out['reserved_units']+=len(R)
    print('t=',t,dict(out))
