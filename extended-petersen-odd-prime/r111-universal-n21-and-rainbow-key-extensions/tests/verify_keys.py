"""Independent exact witness and orbit coverage verifier, no C++ search dependency."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json
D=Path(__file__).parent

def mask(S):return sum(1<<(d-1) for d in S)
def fold(n,d):d%=n;return min(d,n-d)
def sides(n,P):
 assert len(P)==(n-1)//2 and len(set(P))==len(P) and all(0<=x<n for x in P)
 f=[fold(n,b-a) for a,b in zip(P,P[1:]+P[:1])]
 assert sorted(f)==list(range(1,(n+1)//2))
 return tuple(map(frozenset,(f[::2],f[1::2])))
def verify(n):
 k=(n-1)//4;N=2*k;expected={mask(S) for S in combinations(range(1,N+1),k)};W={};reps=0
 for row in (D/f'keys-{n}.tsv').read_text().splitlines():
  nn,S,ok,visited,path=row.split();assert int(nn)==n and ok=='1' and int(visited)>0;S=int(S);P=[int(x) for x in path.strip(',').split(',')]
  A,B=sides(n,P);assert mask(A)==S;reps+=1
  for u in range(1,n):
   if gcd(u,n)!=1:continue
   Q=[(u*x)%n for x in P]
   for shift in (0,1):
    C=Q[shift:]+Q[:shift];C=[(x-C[0])%n for x in C];U,V=sides(n,C);want=mask(fold(n,u*d) for d in (A,B)[shift]);assert mask(U)==want
    W.setdefault(want,C)
 assert set(W)==expected
 for S,P in W.items():assert mask(sides(n,P)[0])==S
 print('PASS n',n,'all',len(W),'distinct masks, from',reps,'representative certificates',flush=True)
 (D/f'keys-{n}-all.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
if __name__=='__main__':
 for n in (21,33):verify(n)
