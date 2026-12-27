from math import gcd,isqrt
def prime(q):return q>1 and all(q%d for d in range(2,isqrt(q)+1))
def partner(k,q,a):
    if a%3: return 1
    return a-2 if a%2==0 or a+2==q or 2*k<a+2 else a+2
num=total=ranks=0
for q in range(11,6000,4):
 if not prime(q):continue
 n=3*q;k=(n-1)//4
 A=[a for a in range(1,2*k+1) if gcd(n,a)>1]
 P=[partner(k,q,a) for a in A]
 assert len(set(P))==len(A)
 assert all(1<=b<=2*k and gcd(b,n)==1 and b%2==a%2 for a,b in zip(A,P))
 if q>=200:
    U={3*(11*q//50+j)+1 for j in range(q//40)}
    assert len(U)==q//40
    for i in U:
      assert i%3==1 and q<2*i-1 and 2*i+4<=2*k
      assert gcd(n,2*i)==gcd(n,2*i-1)==1
      assert not {2*i,2*i-1}&set(P)
      if k%2==0: h=k//2; assert h<i<=2*h and 4*h+1<=3*i
      else:
        isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
        rank=(i if i<r else i-1) if isA else (i-1 if i<r else i-2)
        special=k+2*r-2 if isA else k+2*r
        assert (1 if isA else 2)<=i<=k and i!=r and k+5<=3*i and rank-1+2*i!=special
    ranks+=len(U)
 num+=1;total+=len(A)
print(f'PASS {num} prime q, {total} matching pairs, {ranks} exact safe ranks.')
