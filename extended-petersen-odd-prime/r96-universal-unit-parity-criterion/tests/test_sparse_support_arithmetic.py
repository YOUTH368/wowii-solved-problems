from math import gcd

def prime_factors(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return out
count=total=strong=0
for n in range(9,15001,4):
    k=(n-1)//4
    P=prime_factors(n)
    t=sum(k//p+1 for p in P)
    N=[sum(gcd(n,a)>1 for a in range(1+b,2*k+1,2)) for b in (0,1)]
    assert all(x<=t for x in N)
    s=len(P)
    if min(P)>=2*s+1 and k>=2*s*(2*s+1):
        assert t<=k//2 and max(N)<=k//2
        strong+=1
    count+=1
    total+=sum(N)
print(f'PASS {count} moduli, {total} nonunit lengths counted, {strong} sparse-support cases.')
