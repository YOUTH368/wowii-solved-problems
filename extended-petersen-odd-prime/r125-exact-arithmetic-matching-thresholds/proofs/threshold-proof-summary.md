# Proof summary: arithmetic matching threshold

**Setup.** For a folded residue $a$, record the set of prime divisors of $M$ which divide $a$. Two nonunit types are adjacent precisely when disjoint. For type $A\subseteq[r]$, its weight $w_A=\prod_{i\notin A}(p_i-1)$ counts residue classes modulo $M$. Before folding there are $mw_A$ residues, as in the known radical class partition (Samant–Reddy, arXiv:2501.09771, Theorem 2.0.1). Negation pairs all nonzero residues, giving folded counts

$$
c_A=\frac{mw_A-\mathbf{1}_{A=[r]}}{2}.
$$

**Boolean gap.** Write $\mu_l,\mu_h$ for product probabilities with $0<l_i<h_i<1$. For nonempty proper increasing $F$, the exact minimal gap is the smaller, over nonempty $S$, of the conjunction gap $\prod_{i\in S}h_i-\prod_{i\in S}l_i$ and disjunction gap $\prod_{i\in S}(1-l_i)-\prod_{i\in S}(1-h_i)$. All optimizers have one of those two forms. To prove it, first minimize a weighted objective $E=\alpha\mu_h-\beta\mu_l$ over nonempty increasing families, allowing the full family. Splitting into nested sections on one coordinate with biases $a<b$ yields

$$
E=(1-b)E'(F_0)+bE'(F_1)+\beta(b-a)(\mu_l'(F_1)-\mu_l'(F_0)).
$$

If both sections are nonempty, differing sections incur a strictly positive penalty compared to ignoring the coordinate. If the zero section is empty, recurse in the one section with positive adjusted coefficients. This proves every weighted minimizer is a conjunction. For the nonempty proper gap, an empty zero section gives a conjunction; a full one section gives a disjunction by complement duality with complementary reversed probabilities. Otherwise both sections are nonempty proper and the same strict collapse applies. Direct substitution gives the exact value and equality cases. For cross-intersecting nonempty families with $u_i+v_i<1$, upward-close and take the full transversal dual; the sum becomes one minus the gap for $l=u,h=1-v$. The homogeneous sum value is known from Gupta et al. (BLMS 2023, Theorem 1.4); the heterogeneous product objective of Suda et al. (Math. Program. 2017) is a distinct problem.

**Tutte barriers.** Let $V_0$ be the nonunits and $o(H)$ count odd components. Put

$$
D_n=\max_{W\subseteq V_0}(|W|+o(G_n[W])).
$$

By the Tutte–Berge characterization, a set $W$ containing a unit is connected, hence cannot obstruct an even $K$-set. Every nonunit $W$ extends to a $K$-set if $K>|V_0|$, giving the exact universal deficiency $\max(0,D_n-K)$. If $K\le |V_0|$, a full-support vertex is isolated in an all-nonunit set (for $m\ge3$), giving even failure or no reserved unit in the odd case. For odd sets above this count, deletion of a unit preserves every nonunit barrier. The odd reserve threshold is consequently $D_n+1$. In Lean the deficiency characterization is derived from Mathlib's Tutte theorem by adding mutually adjacent universal dummy vertices of the requisite parity; actual matching extension and restriction prove the unmatched-count equivalence.

**Extremal coefficient.** For a collection $T$ of nonempty active types, let $I(T)$ be the isolated types of its disjointness graph. Saturate each type: isolated vertices contribute twice their population and each nonisolated type component lifts to a connected component. These contributions do not decrease when population grows. The leading coefficient of the saturated barrier is $w(T)+w(I(T))$. For intersecting nonempty type families $I$, let $T_I$ contain the types meeting all of $I$. Maximizing the coefficient is equivalent to maximizing $w(I)+w(T_I)$, including the empty family initially. The empty family is strictly dominated; upward closure preserves $T_I$ and increases weight. Normalize by $M$; with biases $q_i=1/p_i$, the objective becomes $1-(\mu_{1-q}(I)-\mu_q(I))$. Apply the gap theorem. Its conjunction/disjunction values agree for these complementary biases; for each fixed cardinality the largest biases uniquely minimize the value, so the optimum is a prefix of the smallest primes. A disjunction on two or more coordinates is not intersecting. The maximizing collections are therefore exactly the types meeting a minimizing prefix, and the isolated types are exactly the types containing that prefix. When its size is at least two, the remaining types form one nonisolated component (each attaches to the clique of prefix singletons); a one-coordinate prefix has none.

**Finite rounding.** The maximal coefficient is

$$
\Lambda=M\left(1-\min_{1\le j\le r}\frac{\varphi(M_j)-1}{M_j}\right).
$$

All possible coefficients are even: only the full-support weight is odd, and it is counted twice or zero times. Maximal-coefficient barriers equal $m\Lambda/2-1+\eta$ with $\eta\in\{0,1\}$. Parity forces this to be $2\lfloor m\Lambda/4\rfloor$. A smaller coefficient loses at least $m$, and the number of nonisolated odd components is at most $2^r-1$; if $m\ge2^r+1$, this loss exceeds every correction. Hence $D_n$ equals the stated arithmetic threshold exactly. The density limit follows immediately.

**Optional graph implication.** Compatible direction pairs produce connected 4-regular circulants. Their prior verified Hamilton decompositions can align two prescribed key edges in different cycles (otherwise a translation argument forces an odd Hamilton cycle to have even length). A reserved unit gives a Hamilton cycle. Removing the one prescribed edge per cycle and alternating the path edges yields near-perfect matchings, each missing one key-support coordinate. Pair missing coordinates across layers with the corresponding spokes and add the common-support key plus unused spokes. With the prior R121 eventual-key theorem, this gives the stated eventual prefix-test Class-1 domain. Failure of the arithmetic test is not a Class-2 obstruction.
