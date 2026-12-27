"""Independent finite corroboration of safe-block equality and raw-order lifts."""
from functools import lru_cache
from itertools import product
cases=good_cases=safe_cases=lift_cases=0
for a,b in [(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4)]:
    n=a+b; allv=(1<<n)-1; A=(1<<a)-1; B=allv^A
    for mask in range(1<<(a*b)):
        ds=[0]*n
        for i in range(a):
            ds[i]=((mask>>(i*b))&((1<<b)-1))<<a
            for j in range(b):
                if ds[i]>>(a+j)&1: ds[a+j]|=1<<i
        def even(S):
            return sum(1<<i for i in range(n) if S>>i&1 and (ds[i]&S).bit_count()%2==0)
        def independent(S):
            return all(not(ds[i]&S) for i in range(n) if S>>i&1)
        E=even(allv)
        if not independent(E): continue
        good_cases+=1
        @lru_cache(None)
        def order(S):
            if not S:return ()
            for i in range(n):
                if S>>i&1:
                    d=(S&ds[i]).bit_count()
                    if d==0 or d%2:
                        t=order(S^(1<<i))
                        if t is not None:return t+(i,)
            return None
        for side in (A,B):
            opposite=allv^side
            D=sum(1<<i for i in range(n) if opposite>>i&1 and not E>>i&1 and ds[i]&E&side)
            K=side&~E
            U=K
            while True:
                rest=allv^U
                parity=all((ds[i]&U).bit_count()%2==0 for i in range(n) if D>>i&1)
                actual=independent(even(rest))
                assert parity==actual
                cases+=1
                if parity:
                    safe_cases+=1
                    t=order(rest)
                    if t is not None:
                        w=t+tuple(i for i in range(n) if U>>i&1)
                        assert set(w)==set(range(n)) and len(w)==n
                        earlier=0
                        for v in w:
                            d=(ds[v]&earlier).bit_count()
                            assert d==0 or d%2
                            earlier|=1<<v
                        lift_cases+=1
                if not U:break
                U=(U-1)&K
print("PASS safe-block test",good_cases,"qualifying graphs,",cases,"block equivalences,",safe_cases,"safe blocks,",lift_cases,"verified actual lifts")
