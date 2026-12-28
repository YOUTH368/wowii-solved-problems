from math import comb
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from itertools import product
spec=spec_from_file_location('matching',Path(__file__).parent/'test-variable-matching.py')
M=module_from_spec(spec); spec.loader.exec_module(M)
def primes(n):
    out=[]
    for p in range(2,n+1):
        if p*p>n:break
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
    if n>1:out.append(n)
    return out
def closed(k,U):
    a=sum(i%3==0 for i in U);b=sum(i%3==2 for i in U);c=len(U)-a-b;m=(k+1)//3
    L=(2*k)//3-k//2-m+b; H=k//2-m+b
    return (1<<c)*sum(comb(a+b,s) for s in range(max(0,L),min(a+b,H)+1))
cnt=0; masks=0; examples=[]
for k in range(3,66,2):
    n=4*k+1
    if n%3 or len(primes(n))>2: continue
    U=sorted(M.odd_allowed(k))
    if len(U)>13: continue
    actual=0; fixed=0
    for bits in product((0,1),repeat=len(U)):
        T={i for i,b in zip(U,bits) if b}
        L=M.odd_layers(k,T)
        ok=all(sum(a%3==0 for a in x)<=k//2 for x in L)
        assert ok==M.full(n,L)
        actual+=ok
        fixed+=M.fixed(n,L)
        masks+=1
    assert actual==closed(k,U)
    cnt+=1
    examples.append((n,k,len(U),fixed,actual))
print('true n,k,allowed,fixed,variable examples',examples)
print('PASS',cnt,'moduli',masks,'masks')
