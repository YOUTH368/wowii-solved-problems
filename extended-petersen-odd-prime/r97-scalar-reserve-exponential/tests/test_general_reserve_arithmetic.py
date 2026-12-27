from math import gcd

def primes(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.append(n)
    return out
count=total_ranks=total_safe=sparse=0
for n in range(129,25001,4):
    k=(n-1)//4
    P=primes(n);s=len(P)
    L=k//8
    U={i for i in range(k-L+1,k+1) if gcd(n,2*i-1)==gcd(n,2*i)==1}
    allowance=2*sum(L//p+1 for p in P)
    assert len(U)+allowance>=L
    N=[sum(gcd(n,a)>1 for a in range(1+b,2*k+1,2)) for b in (0,1)]
    if min(P)>=4*s+1 and k>=128*(s+1):
        assert len(U)>=n//128 and all(2*x+len(U)<=k for x in N)
        sparse+=1
    if 2*sum(k//p+1 for p in P)+L<=k:
        assert all(2*x+len(U)<=k for x in N)
    for i in U:
        assert 1<=i<=k and 7*k<8*i
        if k%2==0:
            assert k//2<i and k*2+1<=3*i
        else:
            isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
            rank=(i if i<r else i-1) if isA else (i-1 if i<r else i-2)
            special=k+2*r-2 if isA else k+2*r
            assert (1 if isA else 2)<=i<=k and i!=r and k+5<=3*i and rank-1+2*i!=special
    count+=1;total_ranks+=L;total_safe+=len(U)
print(f'PASS {count} moduli, {total_ranks} high ranks, {total_safe} unit-pair reserves, {sparse} sparse exponential cases.')

# Dense radical examples: finite arithmetic instances of the scalar
# reserve criterion, not complete graph enumerations.
from math import prod
for P in [[7,11,13,17],[5,7,11,13,17],[13,17,29]]:
    n=prod(P);k=(n-1)//4;band=k//8
    assert n==4*k+1
    phi=prod(p-1 for p in P)
    imb=0 if any(p%4==1 for p in P) else 2**len(P)
    U=sum(gcd(n,2*i-1)==gcd(n,2*i)==1 for i in range(k-band+1,k+1))
    cap=(phi-2*k-imb)//2
    assert U>=0 and cap>=0
    print(f'ARITHMETIC example n={n}, phi={phi}, exact safe ranks={U}, reserve capacity={cap}, usable exponent={min(U,cap)}.')
