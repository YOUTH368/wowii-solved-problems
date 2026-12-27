"""Random constrained bipartite graphs for Caro-Tuza Problem 14.
Exact elimination for each graph, with memoization and a state cap.
Not a proof of the conjecture."""
import random
from functools import lru_cache
rng=random.Random(94121)
def gen(r,s,e,f):
    # A_o r, A_e e, B_o s, B_e f
    if r%2!=s%2: return
    M=[rng.getrandbits(s) for _ in range(r)]
    if sum(x.bit_count() for x in M)%2!=r%2: M[-1]^=1
    xTarget=sum((1^(M[i].bit_count()%2))<<i for i in range(r))
    yTarget=sum((1^(sum((row>>j)&1 for row in M)%2))<<j for j in range(s))
    assert xTarget.bit_count()%2==0 and yTarget.bit_count()%2==0
    def evenmask(n): 
        z=rng.getrandbits(n);return z^(z.bit_count()%2)
    X=[evenmask(r) for _ in range(f-1)]; last=xTarget
    for z in X:last^=z
    X.append(last)
    Y=[evenmask(s) for _ in range(e-1)]; last=yTarget
    for z in Y:last^=z
    Y.append(last)
    A=r+e;B=s+f;n=A+B
    ds=[0]*n
    for i in range(r):
        for j in range(s):
            if M[i]>>j&1: ds[i]|=1<<(A+j); ds[A+j]|=1<<i
    for j,z in enumerate(X):
        for i in range(r):
            if z>>i&1: ds[i]|=1<<(A+s+j); ds[A+s+j]|=1<<i
    for i,z in enumerate(Y):
        for j in range(s):
            if z>>j&1: ds[r+i]|=1<<(A+j); ds[A+j]|=1<<(r+i)
    assert all(ds[i].bit_count()%2==(i<r or A<=i<A+s) for i in range(n))
    return ds
def solve(ds):
    n=len(ds);counter=0
    @lru_cache(None)
    def rec(S):
        nonlocal counter;counter+=1
        if counter>60000:raise TimeoutError
        if not S:return ()
        cand=[];isolate=[]
        T=S
        while T:
            bit=T&-T;i=bit.bit_length()-1;T^=bit
            d=(ds[i]&S).bit_count()
            if d==0:isolate.append(i)
            elif d%2:cand.append(i)
        if isolate:
            R=S
            for i in isolate:R^=1<<i
            t=rec(R)
            if t is None:return None
            return tuple(isolate)+t
        # Prefer small degrees, then deterministic
        cand.sort(key=lambda v:(ds[v]&S).bit_count())
        for i in cand:
            t=rec(S^(1<<i))
            if t is not None:return (i,)+t
        return None
    try: 
        ans=rec((1<<n)-1)
    except TimeoutError:return 'timeout',counter
    if ans is None:return 'no',counter
    d=(1<<n)-1
    for i in ans:
        k=(ds[i]&d).bit_count();assert not k or k%2;d^=1<<i
    return 'yes',counter
def run():
    totals={'yes':0,'no':0,'timeout':0};mx=(0,None)
    for t in range(15000):
        r=rng.randint(2,14);s=rng.choice([x for x in range(2,14) if x%2==r%2]);e=rng.randint(1,8);f=rng.randint(1,8)
        ds=gen(r,s,e,f)
        res,c=solve(ds); totals[res]+=1
        if c>mx[0]:mx=(c,(r,s,e,f));print('max states',mx,'count',t,flush=True)
        if res=='no': print('COUNTEREXAMPLE',r,s,e,f,ds,flush=True);break
    print('TOTAL',totals,'max',mx,flush=True)
if __name__=='__main__': run()
