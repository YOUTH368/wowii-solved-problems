from math import gcd
def E(x,y):return tuple(sorted((x,y)))
def rev(m,t):return [t+1-i if 1<=i<=t else i for i in range(m)]
def expand(n,a):
 d=gcd(n,a);m=n//d;v=a//d;t=pow(v,-1,m)
 assert d>=3 and 1<t<m-1
 # Base first cycle unit rev t; second scaled rev inverse.
 C=rev(m,t)
 D=[t*x%m for x in rev(m,v)]
 S=[]
 for b,old in enumerate([C,D]):
    J={j for j in range(m) if (j>=2)==bool(b)}
    L=[]
    def path(j):
       cols=([j] if j==0 else list(range(1,m))) if not b else ([j] if j<m-1 else [j,0,1])
       return [((r+1)+a*c)%n for r in range(d-1) for c in (cols if not r%2 else cols[::-1])]
    for x,y in zip(old,old[1:]+old[:1]):
       L.append(a*x%n)
       if y==(x+t)%m:
          assert x in J
          L+=path(x)
       elif x==(y+t)%m:
          assert y in J
          L+=path(y)[::-1]
       else:
          assert (x-y)%m in [1,m-1]
    assert len(L)==len(set(L))==n
    S.append({E(x,y) for x,y in zip(L,L[1:]+L[:1])})
 assert len(S[0])==len(S[1])==n and not S[0]&S[1]
 assert S[0]|S[1]=={E(x,(x+z)%n) for x in range(n) for z in (1,a)}
 return d,m
count=edges=0;ds=set();ms=set()
for n in range(9,401,4):
 for a in range(2,(n+1)//2):
    d=gcd(n,a);m=n//d
    if d<3 or m<3 or a//d in [1,m-1]:continue
    d,m=expand(n,a);count+=1;edges+=2*n;ds.add(d);ms.add(m)
print(f'PASS {count} arbitrary gcd/twist pairs, {edges} actual edges, {len(ds)} distinct row counts, {len(ms)} distinct moduli.')
