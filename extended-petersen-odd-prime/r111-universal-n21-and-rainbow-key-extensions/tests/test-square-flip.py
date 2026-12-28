"""Finite key reachability under square flips; BFS cutoff is not nonexistence proof."""
from collections import deque
from math import comb
from itertools import combinations
def folded(n,a,b):
 d=(b-a)%n
 return min(d,n-d)
def initial(k):
 n=4*k+1
 if k%2==0:
  h=k//2;steps=[]
  for i in range(h+1,2*h+1):steps += [-(2*i-1),2*i]
  for i in range(h,1,-1):steps += [2*i-1,-2*(i-1)]
  steps += [1,-2*h]
  seq=[0]
  for d in steps:seq.append((seq[-1]+d)%n)
  assert seq.pop()==0
  f=tuple(seq)
 else:
  isA=k%4==3;r=3*(k+1)//4 if isA else (3*k+1)//4
  f=[]
  for t in range(2*k):
   if isA:
    if t==2*k-1:w=k+2*r-2
    elif t%2==0:w=t//2
    else:j=(t+1)//2;i=j if j<r else j+1;w=n+j-2*i
   else:
    if t==2*k-3:w=k-1
    elif t==2*k-2:w=k+1
    elif t==2*k-1:w=k+2*r
    elif t%2==0:w=t//2
    else:j=(t+1)//2;i=j+1 if j+1<r else j+2;w=n+j-2*i
   f.append(w%n)
  f=tuple(f)
 valid(n,f)
 return f
def valid(n,f):
 assert len(set(f))==len(f)==(n-1)//2
 D=[folded(n,a,b) for a,b in zip(f,f[1:]+f[:1])]
 assert set(D)==set(range(1,len(f)+1))
 return tuple(D)
def moves(n,f):
 used=set(f);m=len(f)
 for i,x in enumerate(f):
  y=(f[(i-1)%m]+f[(i+1)%m]-x)%n
  if y in used:continue
  g=f[:i]+(y,)+f[i+1:]
  if i==0:g=tuple((z-g[0])%n for z in g)
  yield i,g
def part(n,f):return frozenset(valid(n,f)[::2])
def search(k,maxstates):
 n=4*k+1;f=initial(k);U=set(range(1,2*k+1));P={part(n,f):f};P[frozenset(U-part(n,f))]=f[1:]+f[:1]
 todo=deque([f]);seen={f};paths={f:()}
 while todo and len(seen)<maxstates and len(P)<comb(2*k,k):
  f=todo.popleft()
  for i,g in moves(n,f):
   if g in seen:continue
   seen.add(g);todo.append(g);paths[g]=paths[f]+(i,)
   D=valid(n,g);p=frozenset(D[::2]);P.setdefault(p,g);P.setdefault(frozenset(U-p),g[1:]+g[:1])
 assert all(part(n,f)==p for p,f in P.items())
 print('k',k,'states',len(seen),'total partitions',comb(2*k,k),'reached',len(P),'full',len(P)==comb(2*k,k),'queue',len(todo),flush=True)
 if k==5:
  # A particular partition selecting both members of an adjacent (2i-1,2i) pair:
  for p,g in P.items():
   if any({2*i-1,2*i}<=p for i in range(1,k+1)):
    print('new witness',sorted(p),g,'flip path',paths.get(g),flush=True);break
 return P
if __name__=='__main__':
 for k in [2,3,4,5,6]:search(k,300000)
