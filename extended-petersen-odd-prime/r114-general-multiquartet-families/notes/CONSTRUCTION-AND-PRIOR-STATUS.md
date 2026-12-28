# Equal-support keys with disjoint four-cycle blocks

Let k even and choose m≥1 such that k≥6m+2 and 4m(m+1)≤2k−1. Let n=4k+1, K=k−2m. Remove the m disjoint consecutive quartets Q_i={4i+2,4i+3,4i+4,4i+5}, i=0,…,m−1, as well as closing directions 1,K. The remaining adjacent pairs have lower lengths
  l_j=2j+4m+2 for j<K/2−2m−1,
  l_j=2j+4m+3 after that,
  j=0,…,K−2.
These list all pairs in [4m+2,K−1] and [K+1,2k]. Put their lower endpoints in S, uppers in T, with 1 in S and K in T.

On the core alternating cycle use anchors j=0,…,K−1 and middle n+j−l_j for j<K−1. Edges traverse −l_j,+l_j+1 to the next anchor. The middle values decrease strictly and lie in [3k−2m,n−1], because l_j≤2j+4m+3 and j≤K−2. The closing midpoint K gives +1,−K to 0. Thus the core uses distinct vertices, with K low anchors, the closing midpoint K, and K−1 high regular middle vertices. Its unused middle interval [K+1,3k−2m−1] has length 2k−1.

For each quartet write a=4i+2. Choose any two of {a,a+1,a+2,a+3} in S; put the complement in T. Three choices with a in S are explicitly realized by four-cycles with offsets:
  [a+3,2a+3,a+1,0]  → S={a,a+1}
  [a+3,2a+3,a+2,0]  → S={a,a+2}
  [1,a+1,0,a+3]      → S={a,a+3}.
The other three choices rotate the respective list by one step, swapping the two alternating edge classes. All four vertices are distinct, and actual absolute consecutive differences are the four quartet lengths. The offsets lie in [0,2a+3]=[0,8i+7]. Translate block i by K+1+4i(i+1); its allocated interval has width 8i+8, and ends before the next begins. Total width 4m(m+1) fits in the unused interval. All support vertices of the m quartets are disjoint from each other and from the core. The total number of support vertices is 2K+4m=2k.

Each alternating color is a matching covering the same support, with exactly one edge per assigned folded direction. Their union has one alternating cycle of length 2K and m separate alternating 4-cycles. Thus this is an equal-support key and not a single alternating rainbow cycle. Nor does its slot permutation satisfy the no-two-cycle condition of the centered signed-support construction.

The 6^m literal choices are distinct, since each quartet is disjoint from the other quartets and from core lengths; intersect the connection set with Q_i to recover its selected two-element subset. For n=3q with prime q≥7, the R111 equal-support keyed transfer turns each such key into Class-1 extended Petersen graph. This is not a claim that arbitrary partitions have equal-support keys or a nonisomorphic count.

Formal status: m=1, k=2h≥8 has explicit fully structured Lean construction in SmallQuartet, QuartetCore, QuartetMulticycle, QuartetActual; final QuartetFamily detects quartet subset and counts six choices, and records the two-slot cycle. General m above is a mathematical proof, not yet strict Lean. Regression for general m checks 40,616 structured keys and 20,107,932 actual edges through h=200 (all masks for m≤2, sampled larger m).
