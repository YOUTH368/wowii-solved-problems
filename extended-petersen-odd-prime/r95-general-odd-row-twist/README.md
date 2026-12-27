# Explicit Hamilton decomposition for general nonparallel normalized twists

13 new modules / 79 strict independently replayed endpoints; 131 inherited modules / 678 inherited endpoints in pinned prior packages. Lean 4.33.1, exact source/object/log byte comparisons, standard logical axioms only.

**CompositeGeneralTwistPair.general_twist_pair** proves actual Hamilton pair decomposition of directions {a,1} when n=4k+1=(R+1)m, R positive even, m≥3, a=(R+1)d with 2≤d, 2d<m, gcd(d,m)=1, and inverse t modulo m satisfying 2≤t and t+1<m. This is the general nonparallel normalized twist case, with no external Hamilton-decomposition assumption.

The proof is constructive: two switched base cycles (reverse [1,t] and scaled reverse [1,d]); exact complementary canonical origins; replace each horizontal wrap edge with an alternating snake through R extra rows; disjoint complete interval inventory; duplicate-free spanning closed lists; modular-coordinate transport; exact edge-cover cardinality. The result supplies both actual cyclic permutations and their disjoint exact two-orbit cover, not merely the existence of abstract Hamilton walks.

All components are formalized. Independent finite regression checked 1,656 arbitrary gcd/twist pairs and 899,744 exact edges across 33 row counts. See the proof scope and test script.

The classical one-unit double-loop Hamilton theorem is known (Bermond–Favaron–Mahéo, JCTB 46 (1989), 142–153, DOI 10.1016/0095-8956(89)90040-3). This is a constructive Lean formalization of that local method, not a claim of new mathematical priority. The next step is the arithmetic normalization of every arbitrary nonunit into the appropriate divisor/twist case and subsequent graph-family transfer. No unrestricted extended Petersen conjecture claim is made. AI-assisted proof and independent AI Lean replay are not human peer review.

Replay with the adjacent pinned prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
