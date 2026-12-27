# Closed count of compatible dependent masks when the modulus is divisible by three

Proof outline. Let k=2h, n=8h+1, and 3|n, hence h=3q+1. Actual key slots j range from 0 to 2h−1. R104 showed the fixed adjacent slot partition admits the required simultaneous connected paired directions iff bits agree on the bad pair {6t,6t+1}, except the closing pair which is forced zero. A free slot lies in F=[q,4q]. A nonfree dependent upper slot may switch iff its partner lower slot is switched; these slots form the interval D=[L,q−1] where L=floor((6q+4)/9). The partner p(j)=6q−3j−1 is an injective map into F, and p(j)≡2 mod3, so no partner is itself in a bad equality block. Allowed slots D∪F form an interval.

Separate every bad pair into its common Boolean bit. Every good slot has a singleton root. Remove dependency targets from the roots and attach each to its unique dependent upper center. Roots are disjoint, and the targets of different roots are disjoint. A root with d dependent centers and a forbidden center has exactly 2^d choices (root forced off, leaves free). A root all of whose centers are allowed has 2^d+1 choices (off with any leaves, or on forcing every leaf on). Here d=0,1,2. Disabled roots with d=2 are impossible but not needed for the formula.

The original free family counted exactly 2^(h−c) masks where c=# bad pairs meeting F. Each dependency target gives one independently free Boolean bit in that baseline. On a good dependent root, enabling that root adds one state, replacing 2 by 3; there are g=#D slots of residues 2,3,4,5 modulo 6. A bad pair crossing between D and F, entirely allowed, likewise replaces 2 by 3; let u count such pairs. A bad pair wholly in D replaces 4 by 5 (two independent partner leaves plus the common-on state); let v count those. A D/forbidden bad pair leaves the original partner state unchanged. Bad F/F pairs already appear in the baseline. Thus the exact product is

    2^(h-c-g-u-2v) * 3^(g+u) * 5^v.

There is no loss from overlap, since all affected leaves are distinct and not bad equality slots. The exponent is nonnegative; the baseline independent choices contain all relevant targets.

Closed formulae, using nonnegative integer floor arithmetic:
- c = floor(2q/3)+1−floor((q+4)/6).
- g = q−L − (floor((q+5)/6)−floor((L+5)/6)) − (floor((q+4)/6)−floor((L+4)/6)).
- u = 1 iff q≡1 mod6 and L<q, else 0.
- v = max(0,floor((q+4)/6)−floor((L+5)/6)).

Proof of c: affected pairs l with 3|l and floor(q/2)≤l≤2q. Proof of g: remove residues 0,1 from the half-open integer interval [L,q). Proof of u: a crossing pair must be (q−1,q), which is bad iff q≡1 mod6; the lower slot is dependent iff L<q. Proof of v: both members 6t,6t+1 must lie in D, so ceil(L/6)≤t<floor((q+4)/6).

The independent finite script tests the formula against explicit component products over q=0..1000 and exhaustive all admissible slot masks for q≤4. This is the independently formalized local exact count of compatible dependent constructions, not a necessary condition for arbitrary EPG one-factorability and not the number of all Class-1 graphs. Combining the construction with the internally proved odd cyclic BFM gives the graph-level consequence. No new manuscript or priority claims.
