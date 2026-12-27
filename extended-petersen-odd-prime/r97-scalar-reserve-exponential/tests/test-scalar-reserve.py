from math import gcd,prod
def primes(n):
 out=[];p=2
 while p*p<=n:
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:out.append(n)
 return out
def allowed(k,i):
 if k%2==0:return k//2<i<=k and 2*k+1<=3*i
 isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
 rank=(i if i<r else i-1) if isA else (i-1 if i<r else i-2)
 special=k+2*r-2 if isA else k+2*r
 return (1 if isA else 2)<=i<=k and i!=r and k+5<=3*i and rank-1+2*i!=special
num=eligible=total=paircount=extra=0;dense=[]
for k in range(32,2501):
 n=4*k+1;P=primes(n)
 U0=[x for x in range(1,2*k+1,2) if gcd(n,x)==1]
 U1=[x for x in range(2,2*k+1,2) if gcd(n,x)==1]
 phi=2*(len(U0)+len(U1)); D=prod(1-(1 if p%4==1 else -1) for p in P)
 assert 4*len(U1)==phi+D and 4*len(U0)==phi-D
 assert D==(0 if any(p%4==1 for p in P) else 2**len(P))
 cap=min(2*len(U0)-k,2*len(U1)-k)
 assert 2*cap==phi-D-2*k
 safe=[i for i in range(k-k//8+1,k+1) if gcd(n,2*i-1)==gcd(n,2*i)==1]
 assert all(allowed(k,i) for i in safe)
 if cap>=0:
  eligible+=1;L=min(cap,len(safe));R=safe[:L]
  assert phi>=2*k+2*L+D
  if L: assert phi<2*k+2*(L+1)+D or L==len(safe)
  for b,units in [(1,U0),(0,U1)]:
   reserved={2*i-b for i in R};assert len(reserved)==L and reserved<=set(units)
   remaining=[a for a in units if a not in reserved]
   N=[a for a in range(1,2*k+1) if a%2==b and gcd(n,a)>1]
   assert len(N)<=len(remaining)
   pairs=list(zip(N,remaining))
   assert len(pairs)==len(N) and len({q for p,q in pairs})==len(N)
   assert all(p%2==q%2 and gcd(n,q)==1 and q not in reserved for p,q in pairs)
   paircount+=len(pairs)
  total+=L
  if L>0 and phi<3*k+k%2:extra+=1
  if P==[3,5,19] and len(dense)<10: dense.append((n,L,cap,len(safe)))
 num+=1
print(f'PASS {num} moduli n≤10001; {eligible} feasible scalar capacity; {total} selected safe ranks; {paircount} matched nonunit pairs; {extra} positive-exponential cases beyond older universal threshold.')
print('Dense 3*5*19 examples (n,L,capacity,safe):',dense)
