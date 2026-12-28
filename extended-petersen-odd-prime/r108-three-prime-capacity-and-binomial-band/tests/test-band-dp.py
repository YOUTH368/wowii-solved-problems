"""Independent closed binomial band verification by direct subset-count recurrence.
This tests arithmetic only, not general Class-1 graph recognition."""
from math import comb
from collections import Counter

def U(k):
    r=3*(k+1)//4 if k%4==3 else (3*k+1)//4
    return [i for i in range(1,k+1)
            if i>=2 and i!=r and 3*i>=k+5
            and (i if k%4==3 and i<r else i-1 if k%4==3 or i<r else i-2)-1+2*i != (k+2*r-2 if k%4==3 else k+2*r)]

def count(k):
    u=U(k);allowed=set(u);dp=Counter({0:1})
    for i in range(1,k+1):
        choices=(2*i-1,2*i) if i in allowed else (2*i-1,)
        nxt=Counter()
        for x,m in dp.items():
            for a in choices: nxt[x+int(a%3==0)]+=m
        dp=nxt
    exact=sum(m for x,m in dp.items() if x<=k//2 and 2*k//3-x<=k//2)
    a=sum(i%3==0 for i in u);b=sum(i%3==2 for i in u);c=len(u)-a-b
    L=max(0,2*k//3-k//2-(k+1)//3+b)
    H=min(a+b,k//2-(k+1)//3+b)
    closed=2**c*sum(comb(a+b,s) for s in range(L,H+1))
    assert closed==exact
    return len(u),exact
N=0
for k in range(5,600,6):
    assert (4*k+1)%3==0
    count(k);N+=1
print(f"PASS {N} odd three-divisible orders: direct DP of every allowed switch choice equals exact binomial-band count")
