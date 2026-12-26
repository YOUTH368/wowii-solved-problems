# An explicit odd-prime family of class-1 extended Petersen graphs

**Mathematical report and Lean formalization.** This project concerns Conjecture 3.1 of the 32nd Workshop on Cycles and Colourings, originally proposed by Horák and Rosa in 2005. It proves a particular infinite-parameter family of class-1 extended Petersen graphs, not the full conjecture.

## Result

Let k be odd, k >= 3, and n = 4k+1 be prime. Let S choose one length from each pair {2i-1,2i}, i=1,...,k. The exact admissible swap choices, signed rainbow-cycle construction, and factorization are specified in [proofs/THEOREM.md](proofs/THEOREM.md). Every graph in this family admits a decomposition into exactly 2k+1 edge-disjoint perfect matchings.

In the Lean development, the actual graph is a SimpleGraph on Bool x ZMod (4*k+1). Its two layers have the selected distance set and its complement, plus matching spokes. The theorem EPGHole.HasFactors uses finite sets of **unordered Sym2 edges** of the actual graph, each with one incident edge per vertex, pairwise disjoint, and covering exactly the edge set of this extended Petersen graph. No representation of an edge as an arbitrary directed pair is used as the final graph theorem.

The main formal endpoints are:
- OddEPG.caseA_actual_factors and OddEPG.caseB_actual_factors: actual graph factors under the respective arithmetic swap predicates and prime hypothesis.
- OddEPG.rainbow_key_factors: general conversion of a prescribed alternating rainbow key into a factorization.
- EPGGraph.extendedPetersen_regular in lean/ExtendedPetersenDegree.lean: degree exactly 2k+1, when the chosen positive length set has cardinality k.
- OddEPG.odd_prime_prescribed_factors in lean/OddEPGWideFamily.lean: actual one-factorization for every explicitly allowed swap choice and odd k >= 3 with prime n.
- OddEPG.odd_prime_prescribed_chromaticIndex in lean/OddEPGChromaticIndex.lean: exact chromatic index 2k+1, expressed as a proper coloring of the actual graph edge set and a proof that no smaller proper edge coloring exists. The odd-length no-swap theorem is a special case.

An optimal edge coloring is formally proved by coloring each perfect factor differently and using the degree lower bound.

The broader counting/isomorphism observation in the theorem note is paper-level; Dirichlet's theorem and the external isomorphism results are not reproven here. No claim is made for arbitrary sets S, for composite n, for priority over all related work, or for journal peer-review.

## Formal evidence

See MODULES.txt for the dependency order and verification/checkpoint-count.txt for exact counts. verification/independent-receipts.tsv records source SHA-256, independently compiled artifact SHA-256, both log hashes, and the independent exit code per module. The full author and independently replayed logs are under verification/author and verification/neutral. Their printed axiom dependencies are subsets of propext, Classical.choice and Quot.sound (or empty).

All 31 project modules were independently compiled from exact source, and a subsequent **complete one-shot clean source replay** of the whole project succeeded using a fresh temporary project build directory and pinned, previously prepared external Mathlib libraries. It exited 0 with all 170 standard-axiom or axiom-free checks. Every cold module log is byte-identical to both earlier author and independent replay logs. Thirty of 31 cold artifact hashes match the earlier independent artifacts; the remaining module, OddEPGArithmetic, has the same exact source and log and its cold artifact matches the original author artifact. See [verification/cold/RUN-REPORT.md](verification/cold/RUN-REPORT.md) and the hash table there. No compiled .olean or .ilean files are included. External dependency cache retrieval was not part of this full project replay; binary hashes are historical receipts, not a required reproducibility condition.

The finite JavaScript checks in tests/ are supplementary examples, not substitutes for the general Lean proofs.

## Reproduce

Pin: Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. See external-pins.txt for all external Lake dependency revisions verified in the replay environment.

Dependencies must be prepared first. One possible fresh setup (network access needed) is:
```sh
lake update
lake exe cache get
```
The repository includes the Lean toolchain and Mathlib requirement pin. Ensure the external package revisions match external-pins.txt, and that Mathlib and its dependent libraries have been built or cached. Full external cache retrieval was not tested during the staged independent replay.

Then run:
```sh
MATHLIB_PACKAGES="$PWD/.lake/packages" bash replay.sh
```
Alternatively, supply the directory containing the pinned Mathlib checkout and sibling Lake packages, and optionally LEAN_BIN pointing to the pinned executable. The script checks source and log checksums, external Git revisions, toolchain version, and the local import order; creates a fresh temporary build directory; invokes Lean with one job, asynchronous elaboration disabled and warnings as errors; and compares all author and neutral axiom-check logs. It never imports the project's previous compiled objects.

## Acknowledgments and scope

The key-factor splitting technique is due to Horák–Rosa (2005); the contribution is the explicit prescribed alternating-length construction for an odd-prime family, not the unprescribed rainbow-cycle existence known from classical rho-labeling. See proofs/THEOREM.md for references and limitations. AI assistance was used in developing and formalizing the proof; independent source replay is machine verification, not human referee certification.

## Licenses

Lean source and verification scripts: MIT. Mathematical exposition and documentation: CC BY 4.0. See LICENSE and LICENSE-PROOFS.md. Third-party dependencies retain their respective licenses.
