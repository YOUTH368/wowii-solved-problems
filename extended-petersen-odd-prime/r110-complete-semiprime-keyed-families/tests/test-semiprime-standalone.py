"""Standalone finite independent EPG factorization regression.
This file bundles the same tested constructive routines so no repository-relative
or external package dependencies are required. Default uses the author deficit
grouping; pass --alternative for the independent greedy grouping instead.
Finite tests only, not a general theorem.
"""
import sys,itertools,time,types
from collections import Counter
from math import gcd

B = types.ModuleType('B')
B.__dict__.update(Counter=Counter, gcd=gcd)
exec("def E(a, b):\n    return tuple(sorted((a, b)))\n\ndef orbit(n, d):\n    return {E(x, (x + d) % n) for x in range(n)}\n\ndef translate(n, H, s):\n    return {E((a + s) % n, (b + s) % n) for a, b in H}\n\ndef is_ham(n, H):\n    if len(H) != n:\n        return False\n    adj = [set() for _ in range(n)]\n    for a, b in H:\n        if a == b:\n            return False\n        adj[a].add(b)\n        adj[b].add(a)\n    if any((len(v) != 2 for v in adj)):\n        return False\n    seen = {0}\n    stack = [0]\n    while stack:\n        for v in adj[stack.pop()] - seen:\n            seen.add(v)\n            stack.append(v)\n    return len(seen) == n\ndef folded(n, a, b):\n    d = (b - a) % n\n    return min(d, n - d)\n\ndef key(n, h, first, second):\n    k = 2 * h\n    steps = []\n    for i in range(h + 1, 2 * h + 1):\n        pair = [-(2 * i - 1), 2 * i]\n        if i in first:\n            pair.reverse()\n        steps += pair\n    for i in range(h, 1, -1):\n        pair = [2 * i - 1, -2 * (i - 1)]\n        if i in second:\n            pair.reverse()\n        steps += pair\n    steps.extend([1, -2 * h])\n    assert len(steps) == 2 * k\n    seq = [0]\n    for d in steps:\n        seq.append((seq[-1] + d) % n)\n    assert seq[-1] == 0 and len(set(seq[:-1])) == 2 * k\n    keys = [{}, {}]\n    for i, (a, b) in enumerate(zip(seq, seq[1:])):\n        d = folded(n, a, b)\n        keys[i % 2][d] = E(a, b)\n    assert len(keys[0]) == len(keys[1]) == k and set(keys[0]) | set(keys[1]) == set(range(1, 2 * k + 1))\n    return (set(seq[:-1]), keys)\nstats = Counter()\n\ndef split(n, C, e):\n    u, v = e\n    adj = [set() for _ in range(n)]\n    for a, b in C - {e}:\n        adj[a].add(b)\n        adj[b].add(a)\n    path = [u]\n    prev = None\n    cur = u\n    while cur != v:\n        nxt = next((x for x in adj[cur] if x != prev))\n        path.append(nxt)\n        prev, cur = (cur, nxt)\n    assert len(path) == n and len(set(path)) == n\n    edges = [E(a, b) for a, b in zip(path, path[1:])]\n    return {v: set(edges[::2]), u: set(edges[1::2])}\n\ndef factor_graph(n, common, keys):\n    F0 = {E((0, a), (0, b)) for a, b in keys[0].values()} | {E((1, a), (1, b)) for a, b in keys[1].values()} | {E((0, v), (1, v)) for v in range(n) if v not in common}\n    near = []\n    for side in (0, 1):\n        cyc = key_cycles(n, keys[side])\n        if cyc is None:\n            return False\n        N = {}\n        for l, c in cyc.items():\n            for v, M in split(n, c, keys[side][l]).items():\n                assert v not in N\n                N[v] = {E((side, a), (side, b)) for a, b in M}\n        assert set(N) == common\n        near.append(N)\n    factors = [F0] + [near[0][v] | near[1][v] | {E((0, v), (1, v))} for v in sorted(common)]\n    k = len(keys[0])\n    allV = {(b, x) for b in (0, 1) for x in range(n)}\n    allE = {E((0, v), (1, v)) for v in range(n)}\n    for b in (0, 1):\n        for l in keys[b]:\n            allE |= {E((b, u), (b, v)) for u, v in orbit(n, l)}\n    for F in factors:\n        assert len(F) == n\n        vs = [v for e in F for v in e]\n        assert len(set(vs)) == 2 * n and set(vs) == allV\n    agg = [e for F in factors for e in F]\n    assert len(agg) == len(set(agg)) or len(agg) == 0\n    assert set(agg) == allE and len(factors) == 2 * k + 1\n    stats['graphs'] += 1\n    stats['factors'] += len(factors)\n    stats['edges'] += len(agg)\n    return True", B.__dict__)

grid = types.ModuleType('grid')
grid.__dict__.update(Counter=Counter, gcd=gcd)
exec('from math import gcd\nfrom collections import Counter\nfrom random import Random\n\ndef edge(a, b):\n    return tuple(sorted((a, b)))\n\ndef edges(xs):\n    return {edge(a, b) for a, b in zip(xs, xs[1:] + xs[:1])}\n\ndef rev(m, t):\n    return [t + 1 - i if 1 <= i <= t else i for i in range(m)]\n\ndef unit_pair(n, x):\n    A = gcd(n, x)\n    m = n // A\n    d = x // A\n    t = pow(d, -1, m)\n    assert A % 2 == m % 2 == 1 and 2 * d < m\n    if d == 1:\n        assert A >= 3\n        T = A * (m - 1)\n        L = (A - 1) // 2\n        C = [i // m + A * (i % m if i // m % 2 == 0 else m - 1 - i % m) for i in range(n)]\n        D = [[2 * (i // 4), 2 * (i // 4) + 1, T + 2 * (i // 4) + 1, T + 2 * (i // 4) + 2][i % 4] if i < 4 * L else 2 * L + i - 4 * L for i in range(n)]\n    else:\n        assert 1 < t < m - 1\n        C, D = ([], [])\n        for b, old, L in [(False, rev(m, t), C), (True, [t * z % m for z in rev(m, d)], D)]:\n            J = {j for j in range(m) if (j >= 2) == b}\n\n            def path(j):\n                cols = ([0] if j == 0 else list(range(1, m))) if not b else [j] if j < m - 1 else [j, 0, 1]\n                return [(r + 1 + x * z) % n for r in range(A - 1) for z in (cols if r % 2 == 0 else cols[::-1])]\n            for u, v in zip(old, old[1:] + old[:1]):\n                L.append(x * u % n)\n                if v == (u + t) % m:\n                    assert u in J\n                    L += path(u)\n                elif u == (v + t) % m:\n                    assert v in J\n                    L += path(v)[::-1]\n                else:\n                    assert (u - v) % m in [1, m - 1]\n    assert len(C) == len(D) == n and len(set(C)) == len(set(D)) == n\n    assert edges(C).isdisjoint(edges(D))\n    assert edges(C) | edges(D) == {edge(u, (u + s) % n) for u in range(n) for s in (1, x)}\n    return (C, D)\n\ndef lift_rows(cycles, alpha, m, c, add, special=None):\n    """Replace each wrap seam edge by a disjoint row snake, add even rows.\n    special=color-specific list of wrap orientation labels only for alpha=1, c=±1.\n    """\n    if add == 0:\n        return cycles\n    assert add > 0 and add % 2 == 0\n    origins = []\n    for col, X in enumerate(cycles):\n        W = []\n        for z, (u, v) in enumerate(zip(X, X[1:] + X[:1])):\n            if special is not None:\n                hor = special[col][z]\n                if not hor:\n                    W.append(None)\n                    continue\n            if u[0] == alpha - 1 and v[0] == 0 and (v[1] == (u[1] + c) % m):\n                W.append((u[1], False))\n            elif v[0] == alpha - 1 and u[0] == 0 and (u[1] == (v[1] + c) % m):\n                W.append((v[1], True))\n            else:\n                W.append(None)\n        origins.append(W)\n    sets = [{w[0] for w in W if w is not None} for W in origins]\n    assert all(sets) and sets[0].isdisjoint(sets[1]) and (sets[0] | sets[1] == set(range(m))), (alpha, m, c, sets)\n    ret = []\n    for X, W, J in zip(cycles, origins, sets):\n        Y = []\n        for u, w in zip(X, W):\n            Y.append(u)\n            if w is None:\n                continue\n            j, back = w\n            L = [j]\n            h = (j + 1) % m\n            while h not in J:\n                L.append(h)\n                h = (h + 1) % m\n            P = [(r, z) for r in range(alpha, alpha + add) for z in (L if (r - alpha) % 2 == 0 else L[::-1])]\n            Y += P[::-1] if back else P\n        ret.append(Y)\n    return ret\n\ndef grid_edges(A, m, c):\n    return {edge((i, j), (i, (j + 1) % m)) for i in range(A) for j in range(m)} | {edge((i, j), (i + 1, j)) for i in range(A - 1) for j in range(m)} | {edge((A - 1, j), (0, (j + c) % m)) for j in range(m)}\n\ndef check_grid(X, A, m, c):\n    V = {(i, j) for i in range(A) for j in range(m)}\n    assert all((len(C) == len(V) and set(C) == V for C in X))\n    assert edges(X[0]).isdisjoint(edges(X[1])) and edges(X[0]) | edges(X[1]) == grid_edges(A, m, c)\n\ndef base_grid3():\n    V = [(i, j) for i in range(3) for j in range(3)]\n    E = grid_edges(3, 3, 0)\n    nbr = {u: [v for v in V if edge(u, v) in E] for u in V}\n\n    def dfs(P):\n        if len(P) == 9:\n            if edge(P[-1], P[0]) not in E:\n                return\n            F = E - edges(P)\n            Q = [V[0]]\n            while len(Q) < 9:\n                N = [v for v in nbr[Q[-1]] if v not in Q and edge(Q[-1], v) in F]\n                if not N:\n                    return\n                Q.append(N[0])\n            if len(edges(Q)) != 9 or edges(Q) != F:\n                return\n            for W in (P, Q):\n                if not any((edge((2, j), (0, j)) in edges(W) for j in range(3))):\n                    return\n                if not any((edge((i, 2), (i, 0)) in edges(W) for i in range(3))):\n                    return\n            return [P, Q]\n        for v in nbr[P[-1]]:\n            if v not in P:\n                Z = dfs(P + [v])\n                if Z:\n                    return Z\n    X = dfs([V[0]])\n    assert X\n    return X\nBASE = base_grid3()\n\ndef grid_pair(A, m, c):\n    assert A >= 3 and A % 2 == m % 2 == 1 and (m >= 3) and (0 <= c < m)\n    if c == 0:\n        X = lift_rows(BASE, 3, 3, 0, A - 3)\n        check_grid(X, A, 3, 0)\n        X = [[(j, i) for i, j in C] for C in X]\n        X = lift_rows(X, 3, A, 0, m - 3)\n        X = [[(j, i) for i, j in C] for C in X]\n    else:\n        special = None\n        if c in (1, m - 1):\n            X = [[(0, j) for j in range(m)] for _ in range(2)]\n            special = [[j == 0 for j in range(m)], [j != 0 for j in range(m)]]\n        else:\n            X = [[(0, j) for j in C] for C in unit_pair(m, min(c, m - c))]\n        X = lift_rows(X, 1, m, c, A - 1, special)\n    check_grid(X, A, m, c)\n    return X\n\ndef actual_pair(n, a, b, return_cycles=False):\n    assert n % 2 == 1 and 0 < a < b < n / 2 and (gcd(n, gcd(a, b)) == 1)\n    A = gcd(n, a)\n    m = n // A\n    d = a // A\n    c = b * pow(d, -1, m) % m\n    if A == 1:\n        x = b * pow(a, -1, n) % n\n        C, D = unit_pair(n, min(x, n - x))\n        X = [[a * z % n for z in W] for W in (C, D)]\n    else:\n        X = [[(r * b + j * a) % n for r, j in W] for W in grid_pair(A, m, c)]\n    assert all((len(W) == n and len(set(W)) == n for W in X))\n    assert edges(X[0]).isdisjoint(edges(X[1]))\n    assert edges(X[0]) | edges(X[1]) == {edge(i, (i + s) % n) for i in range(n) for s in (a, b)}\n    return X if return_cycles else (A, m, c)\n\ndef main():\n    cnt = Counter()\n    for n in range(9, 1000, 2):\n        for a in range(1, (n - 1) // 2 - 1):\n            b = a + 2\n            if gcd(n, a) == 1 or gcd(n, b) == 1:\n                continue\n            A, m, c = actual_pair(n, a, b)\n            cnt[\'consecutive_both_nonunit\'] += 1\n            cnt[\'edges\'] += 2 * n\n            cnt[\'zero_twist\'] += c == 0\n            cnt[\'parallel_twist\'] += c in (1, m - 1)\n    R = Random(100)\n    for n in range(9, 400, 2):\n        for _ in range(20):\n            a, b = sorted(R.sample(range(1, (n + 1) // 2), 2))\n            if gcd(n, gcd(a, b)) > 1:\n                continue\n            A, m, c = actual_pair(n, a, b)\n            cnt[\'general_connected\'] += 1\n            cnt[\'edges\'] += 2 * n\n    print(\'C3xC3 base\', BASE)\n    print(\'PASS\', dict(cnt), flush=True)', grid.__dict__)

rectangles = types.ModuleType('rectangles')
rectangles.__dict__.update(Counter=Counter, gcd=gcd)
exec('from math import gcd\nfrom itertools import combinations, product\nfrom collections import Counter\n\ndef edge(n, a, b):\n    return tuple(sorted((a % n, b % n)))\n\ndef cycles(n, ds):\n    return [{edge(n, v, v + d) for v in range(n)} for d in ds]\n\ndef sw(n, G, i, d, x):\n    A = {edge(n, x, x + 1), edge(n, x + d, x + d + 1)}\n    B = {edge(n, x, x + d), edge(n, x + 1, x + 1 + d)}\n    assert A <= G[0] and B <= G[i], (n, d, x, A - G[0], B - G[i])\n    G[0] = G[0] - A | B\n    G[i] = G[i] - B | A\n\ndef validate(n, ds, G):\n    E = set.union(*cycles(n, ds))\n    assert sum(map(len, G)) == len(E) and set.union(*G) == E\n    for C in G:\n        adj = [[] for _ in range(n)]\n        for a, b in C:\n            adj[a].append(b)\n            adj[b].append(a)\n        assert all((len(t) == 2 for t in adj))\n        seen = {0}\n        q = [0]\n        for u in q:\n            for v in adj[u]:\n                if v not in seen:\n                    seen.add(v)\n                    q.append(v)\n        assert len(seen) == n\n\ndef construct(n, B, C):\n    G = cycles(n, [1, B, C])\n    for i, d, x in [(1, B, 0), (1, B, B + 1), (2, C, 1), (2, C, B + 2)]:\n        sw(n, G, i, d, x)\n    validate(n, [1, B, C], G)\n    return G\n\ndef offsets(n, ds, G, exhaust=True):\n    bad = [{v for v in range(n) if edge(n, v, v + d) not in G[i]} for i, d in enumerate(ds)]\n    if sum(map(len, bad)) < n:\n        if exhaust:\n            full = (1 << n) - 1\n            masks = [sum((1 << v for v in b)) for b in bad]\n            rot = lambda m, x: m >> x | (m & (1 << x) - 1) << n - x\n            assert all((masks[0] | rot(masks[1], x) | rot(masks[2], y) != full for x, y in product(range(n), repeat=2)))\n        return True\n    return False', rectangles.__dict__)

M = types.ModuleType('M')
M.__dict__.update(Counter=Counter, gcd=gcd)
exec('from math import gcd\nfrom random import Random\nfrom collections import Counter\nfrom itertools import product\n\ndef matching(A):\n    n = len(A)\n    match = [-1] * n\n    for root in range(n):\n        if match[root] != -1:\n            continue\n        p = [-1] * n\n        base = list(range(n))\n        used = [False] * n\n        used[root] = True\n        q = [root]\n\n        def lca(a, b):\n            seen = [False] * n\n            while True:\n                a = base[a]\n                seen[a] = True\n                if match[a] == -1:\n                    break\n                a = p[match[a]]\n            while True:\n                b = base[b]\n                if seen[b]:\n                    return b\n                b = p[match[b]]\n\n        def mark(v, b, child, bl):\n            while base[v] != b:\n                bl[base[v]] = bl[base[match[v]]] = True\n                p[v] = child\n                child = match[v]\n                v = p[match[v]]\n        finish = -1\n        for v in q:\n            for u in A[v]:\n                if base[v] == base[u] or match[v] == u:\n                    continue\n                if u == root or (match[u] != -1 and p[match[u]] != -1):\n                    b = lca(v, u)\n                    bl = [False] * n\n                    mark(v, b, u, bl)\n                    mark(u, b, v, bl)\n                    for i in range(n):\n                        if bl[base[i]]:\n                            base[i] = b\n                            if not used[i]:\n                                used[i] = True\n                                q.append(i)\n                elif p[u] == -1:\n                    p[u] = v\n                    if match[u] == -1:\n                        finish = u\n                        break\n                    u = match[u]\n                    used[u] = True\n                    q.append(u)\n            if finish != -1:\n                break\n        if finish != -1:\n            v = finish\n            while v != -1:\n                pv = p[v]\n                ppv = match[pv] if pv != -1 else -1\n                match[v] = pv\n                if pv != -1:\n                    match[pv] = v\n                v = ppv\n    return [(i, j) for i, j in enumerate(match) if i < j]\n\ndef can_pair(n, L):\n    m = len(L)\n    A = [[] for _ in range(m + m % 2)]\n    for i in range(m):\n        for j in range(i + 1, m):\n            if gcd(n, gcd(L[i], L[j])) == 1:\n                A[i].append(j)\n                A[j].append(i)\n        if m % 2 and gcd(n, L[i]) == 1:\n            A[i].append(m)\n            A[m].append(i)\n    P = matching(A)\n    return (len(P) * 2 == len(A), P)\n\ndef odd_allowed(k):\n    r = 3 * (k + 1) // 4 if k % 4 == 3 else (3 * k + 1) // 4\n\n    def J(i):\n        return (i if i < r else i - 1) if k % 4 == 3 else i - 1 if i < r else i - 2\n    return {i for i in range(1, k + 1) if i >= 2 and i != r and (3 * i >= k + 5) and (J(i) - 1 + 2 * i != (k + 2 * r - 2 if k % 4 == 3 else k + 2 * r))}\n\ndef odd_layers(k, T):\n    return [[2 * i - 1 + int(i in T) for i in range(1, k + 1)], [2 * i - int(i in T) for i in range(1, k + 1)]]\n\ndef even_layers(h, T):\n    L = [[], []]\n    for j in range(2 * h):\n        r = h + j + 1 if j < h else 2 * h - j\n        a, b = (2 * r - 1, 2 * r if j < h else 2 * h if j == 2 * h - 1 else 2 * r - 2)\n        if j in T:\n            a, b = (b, a)\n        L[0].append(a)\n        L[1].append(b)\n    return L\n\ndef even_allowed(h):\n    free = set(range(h // 3, h // 3 + h))\n    D = {j: 2 * h - 3 * j - 3 for j in range((2 * h + 2) // 9, h // 3)}\n    return (free, D)\n\ndef fixed(n, L):\n    k = len(L[0])\n    B = list(zip(range(0, k - 1, 2), range(1, k, 2))) if k % 2 == 0 else [(k - 2 * j - 2, k - 2 * j - 1) for j in range(k // 2)]\n    return all((gcd(n, gcd(ll[i], ll[j])) == 1 for ll in L for i, j in B))\n\ndef full(n, L):\n    return all((can_pair(n, ll)[0] for ll in L))', M.__dict__)

actual_pair, edges, construct = grid.actual_pair, grid.edges, rectangles.construct
stats = Counter()
def two_cycles(n, a, b):
    a, b = sorted((a, b))
    return tuple(map(edges, actual_pair(n, a, b, True)))

def blocks(n, L):
    A = sorted((x for x in L if x % 3 == 0))
    Q = sorted((x for x in L if x % (n // 3) == 0))
    U = sorted(set(L) - set(A) - set(Q))
    assert len(Q) <= 1 and len(A) <= 2 * len(U) + len(Q)
    R = []
    if Q:
        R.append((Q.pop(), A.pop() if A else U.pop()))
    for u in U:
        R.append((u, *[A.pop() for _ in range(min(2, len(A)))]))
    assert not A and sorted((x for b in R for x in b)) == sorted(L)
    return R

def key_cycles(n, keys):
    cyc = {}
    for S in blocks(n, keys):
        if len(S) == 1:
            G = [B.orbit(n, S[0])]
        elif len(S) == 2:
            G = two_cycles(n, *S)
        else:
            a, b, c = S
            inv = pow(a, -1, n)
            b, c = sorted((B.folded(n, 0, b * inv), B.folded(n, 0, c * inv)), reverse=True)
            G = [{B.E(a * x % n, a * y % n) for x, y in H} for H in construct(n, b, c)]
        for t in range(n):
            ids = [next((i for i, H in enumerate(G) if B.translate(n, {keys[x]}, t) <= H)) for x in S]
            if len(set(ids)) == len(S):
                break
        else:
            raise AssertionError(('no alignment', n, S, keys))
        for x, i in zip(S, ids):
            cyc[x] = B.translate(n, G[i], -t)
        stats[len(S)] += 1
    assert set(cyc) == set(keys)
    for x, H in cyc.items():
        assert B.is_ham(n, H) and keys[x] in H
    assert len(set.union(*cyc.values())) == n * len(keys)
    assert set.union(*cyc.values()) == set.union(*(B.orbit(n, x) for x in keys))
    return cyc
B.key_cycles = key_cycles
def oddkey(n, k, sw):
    isA = k % 4 == 3
    r = 3 * (k + 1) // 4 if isA else (3 * k + 1) // 4
    f = []
    for t in range(2 * k):
        if isA:
            if t == 2 * k - 1:
                w = k + 2 * r - 2
            elif t % 2 == 0:
                w = t // 2
            else:
                j = (t + 1) // 2
                i = j if j < r else j + 1
                w = j - 1 + 2 * i if i in sw else n + j - 2 * i
        elif t == 2 * k - 3:
            w = k - 1
        elif t == 2 * k - 2:
            w = k + 1
        elif t == 2 * k - 1:
            w = k + 2 * r
        elif t % 2 == 0:
            w = t // 2
        else:
            j = (t + 1) // 2
            i = j + 1 if j + 1 < r else j + 2
            w = j - 1 + 2 * i if i in sw else n + j - 2 * i
        f.append(w % n)
    assert len(set(f)) == 2 * k
    keys = [{}, {}]
    for i, (u, v) in enumerate(zip(f, f[1:] + f[:1])):
        keys[i % 2][B.folded(n, u, v)] = B.E(u, v)
    return (set(f), keys)
if "--alternative" in sys.argv:
    sys.argv.remove("--alternative")
else:
    sys.argv.append("--author")
if '--author' in sys.argv:
 sys.argv.remove('--author')
 def blocks(n,L):
  X=set(L);A=sorted(a for a in X if a%3==0);O=sorted(X-set(A));U=sorted(a for a in O if a%(n//3)!=0);d=len(A)-len(O)
  if d<=0:
   L=sorted(L);ok,pairs=M.can_pair(n,L);assert ok
   return [tuple(L[i] for i in pair if i<len(L)) for pair in pairs]
  A0=A[:d];A1=A[d:2*d];U0=U[:d];A=A[2*d:];O=sorted(set(O)-set(U0))
  assert len(A)==len(O)
  return list(zip(U0,A0,A1))+list(zip(A,O))
from math import gcd
B.stats.clear();stats.clear()
def sub(S):
 S=sorted(S)
 for bs in itertools.product((0,1),repeat=len(S)):yield {s for s,b in zip(S,bs) if b}
def full_one(q):
 n=3*q;k=(n-1)//4;assert n==4*k+1
 before=B.stats.copy();bblocks=stats.copy(); t0=time.monotonic()
 conn=set();over=0;counts=Counter()
 if k%2:
  U=M.odd_allowed(k);pats=sub(U);expected=2**len(U)
 else:
  h=k//2;F,D=M.even_allowed(h);pats=(T for T in sub(F|D.keys()) if all(j not in T or p in T for j,p in D.items()));expected=2**(h-len(D))*3**len(D)
 for s in pats:
  if k%2:
   common,keys=oddkey(n,k,s);Ls=M.odd_layers(k,s)
  else:
   h=k//2;f={h+j+1 for j in s if j<h};g={2*h-j for j in s if j>=h}
   common,keys=B.key(n,h,f,g);Ls=M.even_layers(h,s)
  assert set(keys[0])==set(Ls[0]) and set(keys[1])==set(Ls[1]);assert len(keys[0])==len(keys[1])==k
  sig=frozenset(keys[0]);assert sig not in conn;conn.add(sig)
  a=max(sum(x%3==0 for x in K) for K in keys);counts[a]+=1;over+=a>k//2
  assert B.factor_graph(n,common,keys)
 assert len(conn)==expected
 print('PASS',q,n,k,'count',len(conn),'expected',expected,'overloaded',over,'max A histogram',dict(counts),'graph stats',dict(B.stats-before),'blocks',dict(stats-bblocks),'seconds',round(time.monotonic()-t0,2),flush=True)
for q in map(int,sys.argv[1:] or (7,11,19,23)):full_one(q)
print('TOTAL',dict(B.stats),'blocks',dict(stats),flush=True)
