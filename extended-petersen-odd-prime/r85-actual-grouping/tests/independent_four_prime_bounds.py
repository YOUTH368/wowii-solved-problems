"""Independent exhaustive finite prime subset corroboration for universal bounds."""
from itertools import combinations
from fractions import Fraction
P=(5,7,11,13,17,19,23,29,31,37,41,43,47)
checks=0
max_inc=(Fraction(0),())
max_cap=(Fraction(0),(),None)
for m in range(5):
    for s in combinations(P,m):
        total=sum((Fraction(1,p) for p in s),Fraction(0))
        if s!=(5,7,11,13):
            assert total<Fraction(1,2)
            max_inc=max(max_inc,(total,s))
            checks+=1
        for p in s:
            cap=Fraction(1,p)+sum((Fraction(1,q*r) for q,r in combinations([q for q in s if q!=p],2)),Fraction(0))
            assert cap<Fraction(1,4)
            if cap>max_cap[0]: max_cap=(cap,s,p)
            checks+=1
        for k in (1,3,8,17,100):
            if s!=(5,7,11,13):
                assert sum(2*k//p for p in s)<k
                checks+=1
            for p in s:
                assert 2*(2*k//p + sum(2*k//(q*r) for q,r in combinations([q for q in s if q!=p],2)))<k
                checks+=1
print('Max reciprocal sum (ordinary):',max_inc)
print('Max singleton/multi bound:',max_cap)
print('Checks:',checks)
