from functools import lru_cache
from itertools import product
# bitmasks 0,1,2,3,4,5,6,7 identify subsets of a three-element universe.
@lru_cache(None)
def pairable(c):
    if not any(c): return True
    i = max((i for i in range(8) if c[i]), key=lambda i: (i.bit_count(),i))
    z = list(c); z[i] -= 1
    for j in range(8):
        if z[j] and not (i&j):
            z[j]-=1
            if pairable(tuple(z)): return True
            z[j]+=1
    return False

def exact(c):
    k=sum(c); eps=k%2
    m=sum(c[i] for i in range(8) if i.bit_count()>=2)
    cap=all(2*sum(c[i] for i in range(8) if i&p)+eps <= k for p in (1,2,4))
    return cap and 2*m+eps<=k and c[0]>=c[7]+eps

def compositions(k, n=8):
    if n==1:
        yield (k,); return
    for i in range(k+1):
        for tail in compositions(k-i,n-1):
            yield (i,)+tail
counter=0
for k in range(13):
    for c in compositions(k):
        eps=k%2
        if eps and c[0]==0:
            act=False
        else:
            z=list(c); z[0]-=eps
            act=pairable(tuple(z))
        assert act == exact(c), (k,c,act,exact(c))
        counter+=1
print("PASS", counter, "abstract support inventories with sum <=12")
