from collections import Counter
from itertools import product

def data(h):
    l=(2*h+2)//9; t=h//3
    free=set(range(t,t+h)); deps=dict((j,2*h-3*j-3) for j in range(l,t)); leaves=set(deps.values())
    assert len(leaves)==len(deps) and leaves<=free
    assert not (set(deps)&free)
    bad=[{2*j,2*j+1} for j in range(h-1) if (8*h+1)%3==0 and j%3==0]
    bad_union=set.union(set(),*bad)
    assert not (leaves&bad_union)
    groups=bad+[{j} for j in range(2*h) if j not in bad_union|leaves]
    all_groups=[]
    coeff=Counter()
    for C in groups:
        P={deps[i] for i in C if i in deps}
        en=all(i in free or i in deps for i in C)
        coeff[len(P),en]+=1
        all_groups.append((C,P,en))
    sup=set()
    for C,P,en in all_groups:
        assert C and not C&P and not sup&(C|P)
        sup|=C|P
    assert sup==set(range(2*h))
    exps=Counter()
    for (d,en),num in coeff.items():
        factor=2**d+en
        if factor==2: exps[2]+=num
        elif factor==3:exps[3]+=num
        elif factor==4:exps[2]+=2*num
        elif factor==5:exps[5]+=num
        else:assert factor==1
    D=len(deps); U=sum(bool(C&free) for C in bad); DD=sum(C<=deps.keys() for C in bad)
    DZ=sum(len(C&deps.keys())==1 and not C<=free|deps.keys() for C in bad)
    assert exps==Counter({2:h-D-U+DZ,3:D-2*DD-DZ,5:DD}),(h,exps,D,U,DD,DZ)
    if (8*h+1)%3==0:
        assert DD==max(0,(t+4)//6-(l+5)//6),(h,DD)
        assert DZ==int(l<t and l%6==1),(h,DZ)
        assert U==2*t//3+1-(t+4)//6
    return free,deps,bad,all_groups,exps

def valid(T,free,deps,bad):
    return T<=free|deps.keys() and all(j not in T or p in T for j,p in deps.items()) and all(not(T&C) or C<=T for C in bad)

def subsets(P):
    P=list(P)
    for bits in product((0,1),repeat=len(P)):
        yield {p for p,b in zip(P,bits) if b}

def enumerated(h):
    free,deps,bad,groups,exps=data(h)
    truth={frozenset(T) for T in subsets(free|deps.keys()) if valid(T,free,deps,bad)}
    built={frozenset()}
    for C,P,en in groups:
        local=list(subsets(P))+([C|P] if en else [])
        built={x|frozenset(y) for x in built for y in local}
    assert truth==built
    assert len(truth)==2**exps[2]*3**exps[3]*5**exps[5]
    return len(truth)

if __name__=='__main__':
    # Full component partition tests bounded for practical cost; arithmetic inventory
    # verified for a larger range using formulas, without enumerating masks.
    total=sum(enumerated(h) for h in range(2,18))
    for h in range(2,2001): data(h)
    print('PASS exhaustive mask equality h=2..17, valid masks',total)
    print('PASS exact component support, disjointness and exponent inventory h=2..2000')
