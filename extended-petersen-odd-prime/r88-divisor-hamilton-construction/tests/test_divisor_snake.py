from itertools import product
count = edges = 0
maxn=0
for A,M in product(range(3,70,2), repeat=2):
    n=A*M
    if n%4!=1: continue
    T=A*(M-1); L=(A-1)//2
    snake=[]; other=[]
    for i in range(n):
        r,c=divmod(i,M)
        snake.append(r+A*(c if not r%2 else M-1-c))
        t,q=divmod(i,4)
        other.append(([2*t,2*t+1,T+2*t+1,T+2*t+2][q]) if i<4*L else 2*L+i-4*L)
    assert sorted(snake)==sorted(other)==list(range(n))
    fs=[]
    for C in (snake,other):
        f={tuple(sorted((u,v))) for u,v in zip(C,C[1:]+C[:1])}
        assert len(f)==n
        fs.append(f)
    assert not fs[0]&fs[1]
    universe={tuple(sorted((i,(i+d)%n))) for i in range(n) for d in (1,A)}
    assert fs[0]|fs[1]==universe and len(universe)==2*n
    count+=1; edges+=len(universe); maxn=max(maxn,n)
print(f"PASS {count} divisor-direction parameter pairs, {edges:,} actual unordered edges, max modulus {maxn}")
