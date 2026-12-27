"""Independent tests of abstract finite completion; supplementary, not Lean proof."""
from random import Random
from itertools import product
from collections import Counter
rng=Random(1238567)
checked=Counter()
def test(s, eps, repair):
    X=set(s)
    M0={a for a in X if len(s[a])>=2}
    U={a for a in X if not s[a]}
    C={v for pair in repair for v in pair}
    r=len(repair)
    if len(C)!=2*r or not C<=M0 or any(s[a]&s[b] for a,b in repair):
        return
    if len(U)<eps or len(M0)-2*r>len(U)-eps or (len(X)-eps)%2:
        return
    for p in set().union(*s.values()) if s else set():
        if 2*(len(M0)+sum(s[a]=={p} for a in X))>len(X)-eps:
            return
    R=set(sorted(U)[:eps])
    M=M0-C
    V=set(sorted(U-R)[:len(M)])
    assert len(R)==eps and len(V)==len(M)
    Z=X-(C|R|M|V)
    assert len(Z)%2==0 and all(len(s[a])<=1 for a in Z)
    h=len(Z)//2
    assert all(sum(p in s[a] for a in Z)<=h for p in set().union(*s.values())) if s else True
    order=sorted(Z,key=lambda a:(2*min(s[a]) if s[a] else 2*a+1,a))
    pairs=repair+list(zip(sorted(M),sorted(V)))+list(zip(order[:h],order[h:]))
    assert all(a!=b and not s[a]&s[b] for a,b in pairs)
    assert len({v for pair in pairs for v in pair})==2*len(pairs)
    assert {v for pair in pairs for v in pair}==X-R
    checked['instances']+=1
    checked['pairs']+=len(pairs)
    checked['nonzero_repair']+=int(r>0)
    checked['reserve']+=eps
    checked['zero_residual']+=int(not Z)
# Exhaustive small categories, arbitrary sparse vertex ids
for n in range(7):
    for cats in product(range(4),repeat=n):
        s={31*i+2:set(p for bit,p in enumerate((5,7)) if cat&(1<<bit)) for i,cat in enumerate(cats)}
        test(s,n%2,[])
# Random four-prime cases, varied repairs and explicit disjoint multis.
for _ in range(50000):
    n=rng.randrange(1,50)
    s={}
    for i in range(n):
        # bias units and singletons, multitypes less frequent
        category=rng.randrange(10)
        size=0 if category<4 else 1 if category<8 else 2
        s[31*i+2]=set(rng.sample((5,7,11,13),size))
    m=[a for a in s if len(s[a])>=2]
    rng.shuffle(m)
    repair=[]
    for a in list(m):
        if a not in m: continue
        b=next((b for b in m if b!=a and not s[a]&s[b]),None)
        if b is not None and rng.random()<0.5:
            repair.append((a,b));m.remove(a);m.remove(b)
    test(s,n%2,repair)
print(dict(checked))
