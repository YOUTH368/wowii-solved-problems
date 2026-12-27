import random
R=random.Random(100); count=0; slots=0
for h in range(1,300):
 k=2*h
 for _ in range(20):
  T={r for r in range(h+1,k+1) if R.randrange(2)}
  for b in (0,1):
   S=set()
   for j in range(k):
    p=h+j+1 if j<h else 2*h-j
    e=p if j<h else h if j==2*h-1 else p-1
    S.add(2*p-1 if b==(p in T) else 2*e)
   assert S=={2*r-1 if b==(r in T) else 2*r for r in range(1,k+1)}
   slots+=k
  count+=1
for k in range(1,300,2):
 for _ in range(10):
  P=list(range(1,k+1)); R.shuffle(P)
  T={r for r in P if R.randrange(2)}
  for b in(0,1):
   S={2*r-1 if b==(r in T) else 2*r for r in P}
   assert S=={2*r-1 if b==(r in T) else 2*r for r in range(1,k+1)}
   slots+=k
  count+=1
print('PASS',count,'signed sets',slots,'actual length slots')
