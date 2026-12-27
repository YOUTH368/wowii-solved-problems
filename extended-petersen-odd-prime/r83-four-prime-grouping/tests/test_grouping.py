import itertools, random, math
def support(a,P): return tuple(p for p in P if a%p==0)
def group(n,X,P):
    k=len(X); eps=k%2
    U=[]; M=[]; L={}
    for a in X:
        s=support(a,P)
        if not s: U.append(a)
        elif len(s)==1: L.setdefault(s,[]).append(a)
        else:M.append(a)
    singleton=[U.pop()] if eps else []
    pairs=[]
    D=len(M)-len(U)
    if D>0:
        assert P==[5,7,11,13]
        r=(D+1)//2
        A=[a for a in M if support(a,P)==(5,7)][:r]
        B=[a for a in M if support(a,P)==(11,13)][:r]
        assert len(A)==len(B)==r
        pairs+=list(zip(A,B)); rm=set(A+B); M=[a for a in M if a not in rm]
    assert len(M)<=len(U)
    for a in M:pairs.append((a,U.pop()))
    rest=sum(L.values(),[])+U
    half=len(rest)//2
    assert len(rest)%2==0 and all(len(v)<=half for v in L.values())
    pairs+=list(zip(rest[:half],rest[half:]))
    assert sorted([v for pair in pairs for v in pair]+singleton)==sorted(X)
    assert all(math.gcd(n,math.gcd(a,b))==1 for a,b in pairs)
    assert all(math.gcd(n,a)==1 for a in singleton)
    return D
rng=random.Random(20261227)
count=0; maxD=-10**9
for n,P in [(25,[5]),(49,[7]),(121,[11]),(1225,[5,7]),(1105,[5,13,17]),(385,[5,7,11]),(5005,[5,7,11,13]),(25025,[5,7,11,13]),(6545,[5,7,11,17]),(8645,[5,7,13,19])]:
    if n%4!=1:continue
    k=(n-1)//4; full=list(range(1,2*k+1))
    if n==25:
        sets=itertools.combinations(full,k)
    else:
        s=sorted(full,key=lambda a:len(support(a,P)),reverse=True)
        sets=[s[:k],s[k:]]
        for p in P:
            s=sorted(full,key=lambda a:(a%p==0,len(support(a,P))),reverse=True)
            sets += [s[:k],s[k:]]
        for _ in range(60):
            X=rng.sample(full,k);sets.append(X)
            A=set(X);sets.append([a for a in full if a not in A])
    local=-10**9
    for X in sets:
        assert len(X)==k
        D=group(n,X,P);local=max(local,D);count+=1
    maxD=max(maxD,local)
    print(n, 'max adjusted shortage',local)
print('PASS',count,'grouping checks; maximum shortage',maxD)
