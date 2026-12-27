"""Independently exercise the sorted actual residual-set pairing construction."""
from itertools import product
from collections import Counter
checked=0
feasible=0
for h in range(5):
    for cats in product(range(4), repeat=2*h):
        # natural vertices in sparse nontrivial finite set; category 0 = empty support
        S = [7*i+3 for i in range(2*h)]
        support = {v: ({[5,7,11][c-1]} if c else set()) for v,c in zip(S,cats)}
        count=Counter(cats)
        if any(count[c]>h for c in (1,2,3)):
            continue
        feasible+=1
        seq=sorted(S,key=lambda a:(2*min(support[a]) if support[a] else 2*a+1,a))
        assert sorted(seq)==S
        assert all(not (support[seq[i]] & support[seq[i+h]]) for i in range(h))
        checked+=h
    print('half',h,'cumulative feasible',feasible,'pairs',checked)
