# Exact construction sizes and their logarithmic growth

Paper-level derivation from exact finite counts; no Lean analytic limit theorem is asserted. We count distinct literal reduced connection sets in the fixed explicit templates, not every one-factorable extended Petersen graph, nor all graph isomorphism classes. Put n=4k+1, graph order 2n=8k+2, degree 2k+1. Let C(k) denote the odd wide-rank construction for odd k≥3, or the complete dependent-slot construction for even k=2h≥4.

The leading term of log₂ C(k), along each fixed parity/divisibility branch, is

| k parity | 3 divides n? | coefficient of k |
|---|---|---|
| odd | no | 2/3 |
| odd | yes | 5/9 |
| even | no | 1/2+(log₂3−1)/18 = 0.5324979167… |
| even | yes | 5/12+(log₂3−1)/27+(log₂5−2)/108 = 0.4413127602… |

Every remainder is O(1), uniformly over the branch. These are asymptotic counts of the constructed families only. Multiplying the coefficient by 1/4 gives the slope per cyclic modulus n, or by 1/8 gives the slope per total graph order 2n. The smallest of the four slopes per k is the even, 3-divisible case. In particular, a uniform lower bound has exponent about 0.11032819 n, up to an additive constant (equivalently 0.055164095 per graph vertex).

## Elementary proof of leading terms

Odd k: The actual prescribed allowed ranks lie in the contiguous interval from ceil((k+5)/3) through k, excluding the special rank and at most one collision rank. The equality of a swapped middle with the special middle cannot occur for i<r: in case A its equation would be 3i=k+2r−1, in case B 3i=k+2r+2, both impossible because i<r≤k. Above r the collision is one linear equation (collisionTarget in the exact source). Thus the support differs from a top interval of length (2/3)k+O(1) by at most two points. With 3∤n all permitted ranks are independent. If 3|n, exactly the blocks indexed j≡1 mod3 are restricted; there are (1/3)*(k/3)+O(1)=k/9+O(1) such complete pairs in that top interval. Each loses one bit compared with independent choices. The possible boundary pair and deleted individual ranks change exponent by only O(1) (each deleting a rank reduces at most one independent component). This proves the first two rows.

Even k=2h, 3∤n: write d=floor(h/3)−floor((2h+2)/9) = h/9+O(1). Every free slot provides a Boolean bit; d dependent slots each attach to a distinct independent target, replacing two target choices by three joint choices. The exact complete count is 2^(h−d)3^d. Indeed no bad equality pairs are present, roots are all singletons, a dependent root with its target has 3 choices, other free singleton roots have 2, and forbidden singletons have 1. Taking log₂ yields the third row.

Even k=2h, 3|n: write h=3q+1. R105 exact count is 2^(h−c−g−u−2v)3^(g+u)5^v. Its floor expressions give c=q/2+O(1)=h/6+O(1), L=(2/3)q+O(1), g=(2/3)(q−L)+O(1)=2q/9+O(1)=2h/27+O(1), u=O(1), and v=(q−L)/6+O(1)=q/18+O(1)=h/54+O(1). Therefore log₂ C=h−c+(g+u)(log₂3−1)+v(log₂5−2), giving the last row.

The exact counts require the prior explicit key and Hamilton partitions; no new use of BFM beyond the internally proved odd cyclic specialization.

## Useful finite uniform bound (integer arithmetic, no logarithmic formalization)

For every k≥2 the number of literal Class-1 connection sets is at least

    2^(max(0, floor(7k/16)−4)).

This follows from R106 strict Lean endpoint CompositeStrongUniformCount.stronger_uniform_literal. Here is the elementary estimate:
- Odd branch: the earlier bound gives exponent at least 2B−floor((B+1)/3)−4, truncated at zero, with B=floor((k−1)/3). This is at least floor(7k/16)−4.
- Even no-three branch: 2^(h−d)3^d≥2^h.
- Even three-divisible branch: let a=g+u. The exact floor formulas imply 6c≤h+6 and 27g+54≥2h. Since 3^7≥2^11 and 5^7≥2^14,
      C^7 ≥ 2^(7(h−c)+4a)
           ≥ 2^((331/54)h−15).
  Because 331/54 >49/8, the latter exponent is at least 7(floor(7h/8)−3). The inequality with a zero exponent is immediate when the latter truncates. Hence C≥2^(floor(7h/8)−3); this implies the advertised uniform bound. k=2 uses the fixed default graph.

For squarefree n, the published circulant multiplier theorem plus verified layer preservation reduces every isomorphism-class multiplicity to at most φ(n). Dividing the literal count and taking a ceiling retains the same leading logarithmic lower slope, with loss at most log₂ n. Do not claim the multiplier classification was formalized; it remains an explicit literature premise. The exact upper asymptotic for all isomorphism types of these families is bounded by the literal count, so the log slopes are also attained up to O(log n) in these squarefree cases.

## Concrete examples checked from formulas

- n=129, k=32, h=16, q=5. Top-two-block R102 count was 8. R104 independent free interval count is 2^13=8192 (c=3). R105 full dependent template count is exactly 18432=2^11·3²: L=3, D={3,4}, both good dependent slots, g=2,u=v=0. All have degree65 on258 graph vertices. This is not a claim of 18432 nonisomorphic graphs. Since 129=3·43 squarefree, φ(129)=84 and the literature quotient bound gives at least ceil(18432/84)=220 distinct isomorphism types.
- n=137, k=34, h=17, no-three: d=1 and count 2^16·3=196608.
- n=141, k=35, odd, divisible by three: exact wide mask exponent17 and count 131072.
- n=133, k=33, odd, no-three: exponent20, count1048576. This may be compared to HR balanced prime construction only after checking scope; 133 itself is composite.

Independent finite script test_growth.py computed these exact integers and sampled all k=2..2000; these finite checks supplement rather than replace the strict Lean integer lower bound. No claim of solving the unrestricted conjecture or absolute research priority.
