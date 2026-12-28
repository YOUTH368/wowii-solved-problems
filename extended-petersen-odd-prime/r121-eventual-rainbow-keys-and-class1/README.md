# Unconditional eventual rainbow key existence and restricted-domain Class-1 theorem

8 new modules / 65 independently strict replayed checkpoints; 430 inherited modules / 2429 inherited endpoints.

All included original modules have strict author and independent Lean replays with byte-identical source, object and log files and only standard axioms. The separately attributed LinearHadwiger theorem is an independently replayed external dependency, not an added axiom or an original theorem of this project.

## Generic sparse translated-support packing

SparseSupportPacking.asymptotic_sparse_packing establishes a uniform threshold for finite abelian groups. Write n=|G|, and let U_t be a finite tagged family of supports, with at most n tags. If each support has at most eight points, twice the total of the support cardinalities is at most n, and each nonzero group difference occurs within at most

    12(floor(sqrt n)+1)+11

of the supports, then for all sufficiently large n there exist pairwise disjoint translates of every support. This is an actual packing conclusion, not an assumption of a packing or a near-perfect matching.

MainTranslationWeights and MainHypergraph construct the rational-weighted translated-support system with actual reserve-avoiding edge occurrences, exact loads and the necessary codegree bounds. PadMassBudget checks the total padding budget. CompleteMatchingProject applies the prior rational uniformization and independently replayed external near-perfect theorem and projects to original matching occurrences; MainExtraction recovers actual translations and completes the missed tags using the reserve. SparseSupportPacking proves a sufficiently-large-order threshold that meets both the near-perfect and reserve inequalities and combines these verified steps end to end.

## Eventual actual equal-support rainbow keys: all moduli of form 4k+1

EventualRainbowKey.eventual_literal_keys proves:

There is a single N such that, for every k with n=4k+1≥N, and **every** literal subset R of the reduced cyclic directions {1,…,2k} of size k, there exists an actual equal-support rainbow key for R and its complementary direction layer.

The key consists of two matchings on the same 2k vertices of ZMod n, using every reduced direction exactly once in its prescribed layer. Their union need not be a single alternating cycle. The proof first uses the complete finite sparse local family from R120 with r=floor(sqrt n)+1 and the verified factorial bound, then invokes the generic translated-support packing theorem and obtains the exact requested literal layer. No prime-factor, population cap, key-existence assumption or choice of a special layer family is needed for this key theorem.

## End-to-end actual graph theorem

EventualEPGClassOne.eventual_class1 combines that key theorem with the prior proved actual keyed-layer Hamilton-factorization results. It yields chromatic index 2k+1 for every admissible literal balanced layer R of the extended Petersen graph, at all sufficiently large n=4k+1, subject to one of the following precise modulus domains:

1. n is prime;
2. n has at most four distinct prime factors, all at least 5;
3. n has at most three distinct prime factors, with at most floor(k/2) reduced directions divisible by 3 in each complementary layer if 3 divides n;
4. n=3q with q≥7 prime (with no extra layer-population cap).

Independent named corollaries cover each domain, and all end-to-end graph endpoints have the actual HasChromaticIndex statement, not a relaxed combinatorial model. The threshold is common to all literal layer sets. No key-existence condition remains in these graph conclusions.

## Scope

The result solves the eventual key-existence problem in this cyclic direction model and proves an eventual universal-in-the-layer Class-1 result for the four listed modulus domains. It does **not** prove the full extended Petersen conjecture at arbitrary composite moduli outside those domains or for all orders below the threshold. The threshold is an existential, very large proof threshold; no useful small numerical cutoff or graph-isomorphism enumeration is claimed.

The six upstream near-perfect proof modules, original sources, attribution, license, minimal compatibility patch and replay procedure are maintained separately from the new original module/checkpoint counts.

## Checked external proof dependency

The source-only [LinearHadwiger near-perfect matching port](../vendor-linearhadwiger-near-perfect) by Sergey Norin and Raphael Steiner is pinned to the upstream commit and Apache-2.0 license. The compatibility patch is applied locally during replay; no external axiom is used. The third-party library is independently replayed and excluded from the original module/checkpoint counts.
