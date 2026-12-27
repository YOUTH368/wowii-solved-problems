"""Independent direct Cartesian witness oracle for ExactMinPlus list folding."""
from random import Random
from itertools import product
from collections import Counter

def init_entry(s,c,w):
    return s,c,tuple(w)

def algorithm(combine, start, rows, penalty):
    state=list(start)
    for row in rows:
        new={}
        for s,c,w in state:
            for t,d,v in row:
                e=(combine(s,t),c+d,w+v)
                key=e[0]
                if key not in new or e[1]<new[key][1]:
                    new[key]=e
        state=list(new.values())
    best=min(state,key=lambda x:x[1]+penalty[x[0]],default=None)
    return best,state

def raw(combine,start,rows):
    ans=[]
    for x in product(start,*rows):
        s,c,w=x[0]
        for t,d,v in x[1:]:
            s=combine(s,t);c+=d;w+=v
        ans.append((s,c,w))
    return ans

def main():
    rng=Random(198410)
    for i in range(6000):
        m=rng.randrange(1,7)
        M=[[rng.randrange(m) for _ in range(m)]for _ in range(m)]
        combine=lambda s,t:M[s][t]
        penalty=[rng.randrange(10) for _ in range(m)]
        tables=[[init_entry(rng.randrange(m),rng.randrange(10),((r,j),)) for j in range(rng.randrange(6))]for r in range(1+rng.randrange(6))]
        start,*rows=tables
        oracle=raw(combine,start,rows)
        best, dp=algorithm(combine,start,rows,penalty)
        assert all(x in oracle for x in dp)
        assert all(any(x[0]==y[0] and x[1]<=y[1] for x in dp) for y in oracle)
        if rows:assert len(dp)==len(set(x[0] for x in dp))
        assert (best is None)==(not oracle)
        if best:
            assert best in oracle
            assert best[1]+penalty[best[0]]==min(y[1]+penalty[y[0]] for y in oracle)
    print('6000 independent random finite-table exhaustive Cartesian witness comparisons PASS, including arbitrary nonassociative combine, empty rows and start, and duplicate signatures.')
if __name__=='__main__':main()
