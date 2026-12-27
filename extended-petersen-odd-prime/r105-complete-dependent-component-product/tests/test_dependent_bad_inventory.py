from itertools import product
from math import prod

def check(q, exhaustive=False):
    h=3*q+1
    L=(6*q+4)//9
    D=set(range(L,q));F=set(range(q,4*q+1))
    bad=lambda j:j%6 in (0,1)
    p=lambda j:6*q-3*j-1
    targets={p(j) for j in D}
    assert len(targets)==len(D) and targets<=F and not any(map(bad,targets))
    c=sum(bool({2*l,2*l+1}&F) for l in range(h) if l%3==0)
    assert c==2*q//3+1-(q+4)//6
    g=sum(not bad(j) for j in D)
    u=sum(6*t in D and 6*t+1 in F for t in range(q))
    v=sum(6*t in D and 6*t+1 in D for t in range(q))
    assert g==q-L-((q+5)//6-(L+5)//6)-((q+4)//6-(L+4)//6)
    assert u==int(q%6==1 and L<q)
    assert v==max(0,(q+4)//6-(L+5)//6)
    e=h-c-g-u-2*v
    assert e>=0
    expected=2**e*3**(g+u)*5**v
    base=set(range(2*h))-targets
    root=lambda j:2*(j//2) if bad(j) else j
    centers={}
    for j in base:centers.setdefault(root(j),set()).add(j)
    factor=prod(2**len(C&D)+int(C<=D|F) for C in centers.values())
    assert expected==factor
    if exhaustive:
        count=0
        A=sorted(D|F)
        for bits in product((0,1),repeat=len(A)):
            S={j for j,b in zip(A,bits) if b}
            if any(j in S and p(j) not in S for j in D):continue
            if any((2*l in S)!=(2*l+1 in S) for l in range(h) if l%3==0):continue
            count+=1
        assert count==factor
    return expected
for q in range(1001):
    check(q,q<=4)
print("1001 exact closed-product tests, q=0..1000; exhaustive masks q<=4: PASS")
print("q,h,count", [(q,3*q+1,check(q)) for q in range(1,7)])
