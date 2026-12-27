# R92: reflected matching and exponential families down to p=5

R91 established a parity-preserving matching for semiprimes n=pq at p≥7 with a suitable separating-band inequality. The low p-divisible class used either v=a/p or v+2q. R92 lowers that partner band by choosing v when p does not divide v, otherwise 2q−v. The reflected choice is congruent to −v modulo q; the two residue subfamilies v and −v modulo q are disjoint because 0<2v<q. The partners remain units, same parity, injective, and below 2q. The high q-divisible class is unchanged, with partners above p(q−11)/2. The new separating inequality 4q<p(q−11) therefore suffices for p≥5. For all q≥56 it holds automatically. The new sign-congruent divisor bridge uses the earlier exact equality of the unordered edge orbits for a and −a, and supplies Hamilton decompositions for either sign without an external BFM assumption.

The actual odd/even folded default graph theorem therefore applies to distinct primes 5≤p<q satisfying n=pq≡1 mod4 and 4q<p(q−11). In particular this covers p=5 and all primes q≡1 mod4 at least 61. Six full independent graph tests at n=305,365,445,505,217,209 checked 1026 complete factors and 386058 exact graph edges.

## Exponential signed families

For distinct primes p≥5, q≥200 and n=pq≡1 mod4, choose shifted candidate ranks 
i=p(floor(11q/50)+j)+r, 0≤j<floor(q/200), 1≤r≤floor(p/2).
They satisfy 11n≤50i+49p and 200i≤45n+100p, placing both lengths 2i−1 and 2i strictly between the new low and high partner bands, 4q<2(2i−1)≤2(2i)<p(q−11). Their residues avoid p, and at most one candidate in each fixed j row has either length divisible by q. The admissibility inequalities are verified directly for the even key and both odd keys, including exclusion of the special-middle collision in the odd cases (this shifted rectangle is above the collision rank, unlike R91's lower rectangle).

The generic protected matching swap lemmas imply that every subset of the retained ranks gives a class-1 extended Petersen graph. Membership of each original odd length recovers the switch bit, so the count is at least 2^(floor(q/200)*(floor(p/2)−1)), uniformly at least 2^floor(n/2000). This includes fixed p=5 and grows exponentially in n. It counts distinct literal connection sets, not pairwise nonisomorphic graphs. No arbitrary connection-set or full conjecture claim is made.

The ten complete signed graph regressions at n=305,365,1145,1165,1205 tested two nonempty switch patterns each, including explicit shifted-rectangle examples at p=5 and q=229,233,241. All 4190 perfect factors and 4350710 exact graph edges checked. Four larger key/matching-only tests at n=1477 and 2321 are not complete graph factor regressions.

Five modules and 27 endpoints were independently replayed with identical source/object/log hashes; no external BFM, matching or key hypothesis remains in the final family theorem.

## Exact closure of the small-band exceptions

CompositeAllSignedSemiprimeDefault proves that the separating-band inequality fails only at the nine possible (p,q) pairs (5,13), (5,17), (5,29), (5,37), (5,41), (5,53), (7,11), (7,19), (7,23) under distinct primes p≥5 and pq≡1 mod4. Nine finite kernel-checked matching certificates cover those cases, using the same divisor-scaling graph argument. This gives the unconditional literal odd/even default-partition theorem for every distinct prime product n=pq≡1 mod4, p≥5, with no band restriction. The additional module's 12 endpoints have exact independent strict source replay. Total R92: 6 modules, 39 checkpoints, exact author manifest 18 files.
