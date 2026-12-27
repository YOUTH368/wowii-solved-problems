# Constructive Hamilton pair decomposition at arbitrary odd cyclic order

## Exact final formal endpoints

In CompositeOddBFMActual:

* odd_connected_actual: for any n=k+1 odd, k≥2, and nonzero residues a,b in ZMod n with a≠b and a≠−b, connectivity of the actual double-loop Cayley graph implies PairDecomp k a b. The conclusion supplies two bijective cyclic enumerations, disjoint unordered edge sets and their exact union equal to edgeCover {a,b}. There is no BFMAt, ZeroGridAt, Hamilton decomposition or existence hypothesis left.
* bfm_actual: for every k>0, the original CompositePairCycles.BFMAt k predicate (modulus 4k+1) is discharged.
* whole_block_actual: for k≥32, constructs exactly 2^floor((4k+1)/64) distinct literal connection sets with chromatic index 2k+1, with no prime-factor, totient, rainbow-key or BFMAt premise.
* whole_default_actual: for every k≥2, the odd/even positive folded length partition gives optimal chromatic index.

All these final endpoints have only propext, Classical.choice, Quot.sound in their Lean axiom dependency reports. The graph connectivity and distinct-direction hypotheses of the Hamilton theorem are ordinary mathematical conditions, not a decomposition assumption. BFMAt is a proven conclusion, not an axiom. The resulting whole-block graph family is unconditional under its stated size threshold.

## Structure of the construction

1. Normalize one unit direction to 1; generalize the previous snake and nonparallel fixed-seam constructions from 4k+1 to arbitrary positive odd order. This yields a complete one-unit cyclic Hamilton pair for arbitrary odd order.
2. For a connected nonunit direction pair, set A=gcd(n,a), m=n/A, d=a/A. Both A,m odd≥3; m is coprime to d, A is coprime to b. Choose c with dc≡b mod m. Actual coordinate bijection (r,j)↦rb+A d j modulo n identifies column, row, and twisted-wrap directions.
3. For c≠0, construct a tagged one-row base. In the nonparallel unit case switch two edges of each unit cycle; for nonunit c, the one-unit decomposition is mixed because a Hamilton cycle cannot stay inside a proper subgroup. If either complementary cycle omitted the nonunit direction it would take the entire unit-edge orbit and force its complement to be a nonunit-only cycle, impossible. For c=±1, preserve geometrically parallel copies as distinct direction tags and exchange copies at one edge, yielding both seam sets nonempty.
4. For each cycle, its horizontal seam origins form a nonempty subset of cyclic columns; their intervals partition the columns. Insert any positive even number of rows by replacing each tagged seam occurrence with its snake through the corresponding interval. The list expansion is injective, spanning, and a closed chain. Assign actual edge tags by interval starts and ends; complementary base seam sets imply complementary color classes. Lifted cycles have injective tag lists and disjoint exact coverage, retaining both horizontal seam witnesses and old vertical seams.
5. For c=0, start with explicit tagged 3×3 Cartesian base and verify both column/row seam witnesses by kernel decide. Expand rows from 3 to A while preserving both, transpose, expand from 3 to m, and transpose back. This yields an actual ColoredPair A m c including the zero twist.
6. Transport the entire tagged pair to ZMod n; direction tags remain injective since the actual signed directions are distinct and nonself-opposite in odd order. Connectivity implies gcd criterion by reduction modulo any common prime; positive folded signs can be chosen without changing the double-loop graph. This proves arbitrary odd-order PairDecomp. The R100 whole-block signed rainbow key construction then gives disjoint perfect matching factors of actual extended Petersen graphs.

## What this does and does not establish

The full connected degree-four finite abelian Cayley Hamilton decomposition theorem is classical: Bermond, Favaron and Mahéo, Journal of Combinatorial Theory, Series B 46 (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3. The current construction is a direct fully formalized odd cyclic specialization of its known two-row lifting method. We do not claim a novel mathematical proof of BFM generally or a new result for other finite abelian groups. The main EPG consequence uses its exact formal discharge, not an external BFM premise.

Horák and Rosa, Discrete Mathematics (2005), DOI 10.1016/j.disc.2005.03.023, balanced prime families and exponential remark, remain relevant prior work. We count distinct literal connection sets, not necessarily pairwise nonisomorphic graphs. The arbitrary-connection-set EPG conjecture remains open; no claim of general resolution. Independent machine replay does not replace human peer review or establish historical originality.

## Regression evidence

The previous independent direct odd-grid test (now included with standalone dependency files) verified 2,985 consecutive both-nonunit pairs, 3,762 general connected pairs, and 5,483,754 actual orbit edges; 423 zero-twist samples. Actual whole EPG verification checked 22 full graphs, 3,232 perfect factors, 1,802,044 exact edges, and 1,592 pair blocks, including 258 both-nonunit blocks. At n=945 all 14 whole-block switches work despite totient density approximately 0.457. The tests are corroborative; the unconditional graph conclusions here follow from the strict formal theorems.
