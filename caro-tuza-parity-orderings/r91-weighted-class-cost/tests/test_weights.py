from itertools import combinations
import random
rng=random.Random(91)
count=0
for trial in range(1000):
    n=rng.randrange(0,14)
    ws=sorted(rng.randrange(0,10**8) if trial%2 else rng.randrange(0,5) for _ in range(n))
    F=[0]
    for w in ws:F.append(F[-1]+w)
    for q in range(n+1):
        assert F[q]==min([sum(c) for c in combinations(ws,q)])
        assert F[q]==max([0]+[F[r]+(q-r)*ws[r] for r in range(n)])
        count+=1
print("PASS",count,"exact weighted-selection and affine epigraph checks")
