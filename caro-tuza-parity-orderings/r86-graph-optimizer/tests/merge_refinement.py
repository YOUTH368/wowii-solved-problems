"""Independent finite sanity test of refinement, local charges and arbitrary interleavings."""
from random import Random
from itertools import product
from collections import Counter

def defect(a,b,B):return int(a>0 and a%2==0 and (not B or b>0))
def sig(a,b):return a%2,a==0,b==0
def add(u,v):return u[0]^v[0],u[1] and v[1],u[2] and v[2]
def dc(s,B):return int(s[0]==0 and not s[1] and (not B or not s[2]))
def cost(order,A,B,charge=lambda v:True):
 return sum(defect(sum(A[v][u] for u in order[:i]),sum(A[v][u] for u in order[i+1:]),B) for i,v in enumerate(order) if charge(v))
def profile(order,A,cover):
 return [(v,sig(sum(A[v][u] for u in order[:i] if u not in cover),sum(A[v][u] for u in order[i+1:] if u not in cover)))for i,v in enumerate(order) if v in cover]
def run(r):
 k=r.randrange(0,5);co=list(range(k));r.shuffle(co);comps=[];n=k
 for i in range(r.randrange(0,5)):
  t=r.randrange(1,5);m=r.randrange(1,10)
  bases=[r.randrange(t) for _ in range(m)]
  masks=[r.randrange(2**k) for _ in range(m)]
  D=[[0]*t for _ in range(t)]
  for j in range(t):
   for h in range(j,t):D[j][h]=D[h][j]=r.randrange(2)
  verts=list(range(n,n+m));n+=m
  comps.append((t,m,bases,masks,D,verts))
 A=[[0]*n for _ in range(n)]
 for i in range(k):
  for j in range(i):A[i][j]=A[j][i]=r.randrange(2)
 rows=[]
 for t,m,bases,masks,D,verts in comps:
  for a,u in enumerate(verts):
   for h in range(k):A[u][h]=A[h][u]=(masks[a]>>h)&1
   for b,v in enumerate(verts):
    if u!=v:A[u][v]=D[bases[a]][bases[b]]
  label={u:u for u in range(k)}
  label.update({v:k+(2**k*bases[a]+masks[a])for a,v in enumerate(verts)})
  assert all(0<=c<k+t*2**k for c in label.values())
  def H(a,b):
   if a<k and b<k:return A[a][b]
   if a<k:return ((b-k)%2**k>>a)&1
   if b<k:return ((a-k)%2**k>>b)&1
   return D[(a-k)//2**k][(b-k)//2**k]
  for u,v in product(label,repeat=2):
   if u!=v:assert A[u][v]==H(label[u],label[v])
  gaps=[[] for _ in range(k+1)]
  for v in verts:gaps[r.randrange(k+1)].append(v)
  local=[]
  for j,g in enumerate(gaps):
   r.shuffle(g);local+=g
   if j<k:local.append(co[j])
  word=[label[v] for v in local]
  assert Counter(word)==Counter(label.values())
  wp=[(a,sig(sum(H(a,b) for b in word[:j] if b>=k),sum(H(a,b) for b in word[j+1:] if b>=k)))for j,a in enumerate(word) if a<k]
  assert profile(local,A,co)==wp
  costs=[]
  for B in (False,True):
   c=cost(local,A,B,lambda u:u>=k)
   wc=sum(defect(sum(H(a,b) for b in word[:j]),sum(H(a,b) for b in word[j+1:]),B)for j,a in enumerate(word)if a>=k)
   assert c==wc;costs.append(c)
  rows.append((local,set(verts)|set(co),wp,costs,gaps))
 for z in range(2):
  union=[]
  for g in range(k+1):
   rem={i:list(row[4][g]) for i,row in enumerate(rows) if row[4][g]}
   while rem:
    i=r.choice(list(rem));union.append(rem[i].pop(0))
    if not rem[i]:del rem[i]
   if g<k:union.append(co[g])
  assert sorted(union)==list(range(n))
  for local,S,P,C,G in rows:assert [v for v in union if v in S]==local
  covered=[]
  for i,u in enumerate(co):
   s=sig(sum(A[u][v] for v in co[:i]),sum(A[u][v] for v in co[i+1:]))
   for local,S,P,C,G in rows:s=add(s,P[i][1])
   covered.append(s)
  for B in (False,True):
   assert cost(union,A,B)==sum(C[B] for _,_,_,C,_ in rows)+sum(dc(s,B) for s in covered)

r=Random(864028)
for i in range(1800):run(r)
print('1800 independent random typed graph families; 3600 arbitrary interleavings; 7200 full A/B charge comparisons PASS; exact per-component adjacency/code/profile/multiplicity checked.')
