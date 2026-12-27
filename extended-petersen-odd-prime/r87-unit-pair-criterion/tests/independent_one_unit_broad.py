"""Broader independent regression of the known BFM one-unit row expansion."""
from pathlib import Path
import sys
from math import gcd
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from independent_one_unit_construction import construct
stats=Counter()
for n in range(5,150,2):
    if n in (25,49,65,77,85,125): continue  # already tested in R86; no duplicate count
    for a in range(1,(n+1)//2):
        for b in range(a+1,(n+1)//2):
            if gcd(n,a)!=1 and gcd(n,b)!=1:continue
            construct(n,a,b)
            if gcd(n,b)!=1:u,v=b,a
            else:u,v=a,b
            alpha=gcd(n,u);m=n//alpha
            c=v*pow(u//alpha,-1,m)%m
            stats['checked']+=1
            stats['nonunit_pair']+=int(alpha>1)
            stats['parallel_artificial_base']+=int(c in (1,m-1))
            stats['artificial_base_m3']+=int(m==3)
            stats['expansion_steps']+=(alpha-1)//2
print(dict(stats))
