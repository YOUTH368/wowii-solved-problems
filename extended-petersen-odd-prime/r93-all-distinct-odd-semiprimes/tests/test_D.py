from math import gcd
num=edges=0
for q in range(7,160,4):
 n=3*q
 for c in range(1,(q+1)//2):
  if gcd(c,q)!=1: continue
  a=3*c
  C=[a+1-i if 1<=i<=a else 3*a+3-i if a+2<=i<=2*a+1 else i for i in range(n)]
  D=[((i+1)*a if i<q else 1 if i==q else 1+(2*q-i)*a if i<2*q-1 else 2+(i-(2*q-3))*a if i<3*q-1 else 1+a)%n for i in range(n)]
  assert len(set(C))==len(set(D))==n
  ec={frozenset((x,y)) for x,y in zip(C,C[1:]+C[:1])};ed={frozenset((x,y)) for x,y in zip(D,D[1:]+D[:1])}
  assert len(ec)==len(ed)==n and ec.isdisjoint(ed)
  actual={frozenset((x,(x+d)%n)) for x in range(n) for d in (1,a)}
  assert ec|ed==actual
  num+=1; edges+=2*n
print(f'Independent exact integer test PASS: {num} pairs / {edges} actual edges.')
