# All admitted rainbow-key constructions at semiprime moduli n=3q

5 new modules / 22 strict independently replayed endpoints; 295 inherited modules / 1650 inherited endpoints.

Let n=4k+1=3q, q≥7 prime. For **every** k-element subset X of the folded directions 1,…,2k and arbitrary key starts, this round constructs a Hamilton decomposition of the X-direction circulant with one distinct Hamilton cycle containing each specified orbit edge. No restriction on the number of multiples of 3 remains.

Write A for the population of directions divisible by 3 and B for the complement. Every 3-divisible direction has gcd(n,a)=3; the complement contains at most one nonunit (the direction divisible by q). If |A|≤|B|, the previously verified two-prime coprime-grouping route works. Otherwise put δ=|A|−|B|. The R109 bucket theorem selects two disjoint δ-element subsets of A and a δ-element unit subset of B. The cardinality bound |A|+1≤2|B| ensures enough true units. Equivalences on equal-size finite buckets form δ triples, each one unit plus two gcd-exactly-3 directions. Each uses R109's keyed Hamilton triple theorem. The remaining subsets of A and B have equal cardinality; they pair by a bijection, every pair coprime as a pair of directions modulo n. The union of all blocks is the full X, disjoint, so this yields the exact keyed Hamilton partition including all prescribed edges.

The actual graph-level transfer yields a partition of every literal edge into 2k+1 perfect matchings whenever an alternating rainbow key exists. In particular:
- for n=8h+1=3q, every previously admitted dependent even-key mask is Class 1, with no prime-three population or fixed-pair restriction;
- for odd k, every previously admitted odd-key subset is Class 1, with no such restriction;
- the entire ternary/binary even-choice family comprises exactly 2^(h-d)·3^d literal connection sets, d=⌊h/3⌋−⌊(2h+2)/9⌋ (natural subtraction), all factorable;
- the entire odd safe family comprises exactly 2^|U| literal connection sets for U the known allowed ranks, all factorable.

These are actual graph factorizations rather than merely arithmetic grouping, and are not assertions about pairwise nonisomorphism. Results apply to admitted keys, not to arbitrary connection sets for which an alternating rainbow key might not exist. The unrestricted extended-Petersen conjecture remains open.

Independent exhaustive finite checks cover all 722 admitted masks for q=7,11,19,23 (n=21,33,57,69), including 14 formerly overloaded masks. They verify 23,782 perfect matchings and 1,563,294 actual edges, with no omissions or overlaps. The bundled standalone regression (Python standard library only) reruns the 722 masks with the exact deficit grouping, and the alternative greedy test additionally checked 8,192 masks at n=93 (32 overloaded, 385,024 perfect matchings and 35,807,232 actual edges); use --alternative 31 to rerun that larger case. The tests supplement the general Lean proof; they are not its basis. No human peer-review or unconditional novelty claim. The Hamilton pair theorem is classical; the explicit keyed triple construction and the resulting exact layer regrouping connect to it via the R109 result.
