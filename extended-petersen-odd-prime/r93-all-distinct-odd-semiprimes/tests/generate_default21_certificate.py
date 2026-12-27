from pathlib import Path
import sys,contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    import independent_full_composite_examples as B
    from independent_two_orbit_test import find
n=21;k=5
f=[0,18,1,17,2,14,3,4,6,13]
keys=[{},{}];slots=[[],[]]
for i,(u,v) in enumerate(zip(f,f[1:]+f[:1])):
    d=B.folded(n,u,v)
    keys[i%2][d]=B.E(u,v);slots[i%2].append(d)
assert set(keys[0])=={1,3,5,7,9};assert set(keys[1])=={2,4,6,8,10}
def partition(n,L):
    return ({1},[(3,7),(9,5)]) if 1 in L else ({4,8,10},[(6,2)])
def two_cycles(n,a,b):
    result,nodes=find(n,a,b,1000000)
    assert result is not None
    return result
B.partition=partition;B.two_cycles=two_cycles
def seq(E):
    adj=[set() for _ in range(n)]
    for x,y in E:adj[x].add(y);adj[y].add(x)
    path=[0];prev=None
    for _ in range(n-1):
        w=min(y for y in adj[path[-1]] if y!=prev)
        prev=path[-1];path.append(w)
    assert len(set(path))==n and 0 in adj[path[-1]]
    return path
C=[]
for s in [0,1]:
    P=B.key_cycles(n,keys[s]);assert P is not None
    C.append([seq(P[d]) for d in slots[s]])
assert B.factor_graph(n,set(f),keys)
print('f',f,'slots',slots)
print(C)
print('PASS actual graph')
