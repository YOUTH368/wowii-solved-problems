# Explicit odd- and even-parameter prime-order families of class-1 extended Petersen graphs

**Mathematical report and Lean formalization.** This project concerns Conjecture 3.1 of the 32nd Workshop on Cycles and Colourings, originally proposed by Horák and Rosa in 2005. It proves specified odd- and even-parameter prime-order families of class-1 extended Petersen graphs, not the full conjecture (which excludes the Petersen graph itself).

## Odd-parameter result

Let k be odd, k >= 3, and n = 4k+1 be prime. Let S choose one length from each pair {2i-1,2i}, i=1,...,k. The exact admissible swap choices, signed rainbow-cycle construction, and factorization are specified in [proofs/THEOREM.md](proofs/THEOREM.md). Every graph in this family admits a decomposition into exactly 2k+1 edge-disjoint perfect matchings.

In the Lean development, the actual graph is a SimpleGraph on Bool x ZMod (4*k+1). Its two layers have the selected distance set and its complement, plus matching spokes. The theorem EPGHole.HasFactors uses finite sets of **unordered Sym2 edges** of the actual graph, each with one incident edge per vertex, pairwise disjoint, and covering exactly the edge set of this extended Petersen graph. No representation of an edge as an arbitrary directed pair is used as the final graph theorem.

The main formal endpoints are:
- OddEPG.caseA_actual_factors and OddEPG.caseB_actual_factors: actual graph factors under the respective arithmetic swap predicates and prime hypothesis.
- OddEPG.rainbow_key_factors: general conversion of a prescribed alternating rainbow key into a factorization.
- EPGGraph.extendedPetersen_regular in lean/ExtendedPetersenDegree.lean: degree exactly 2k+1, when the chosen positive length set has cardinality k.
- OddEPG.odd_prime_prescribed_factors in lean/OddEPGWideFamily.lean: actual one-factorization for every explicitly allowed swap choice and odd k >= 3 with prime n.
- OddEPG.odd_prime_prescribed_chromaticIndex in lean/OddEPGChromaticIndex.lean: exact chromatic index 2k+1, expressed as a proper coloring of the actual graph edge set and a proof that no smaller proper edge coloring exists. The odd-length no-swap theorem is a special case.

An optimal edge coloring is formally proved by coloring each perfect factor differently and using the degree lower bound.

The broader counting/isomorphism observation in the odd-family theorem note is paper-level; Dirichlet's theorem and the external isomorphism results are not reproven here. No claim is made for arbitrary sets S, for composite n, for priority over all related work, or for journal peer-review.

## Even-parameter extension

Let k=2h with h >= 1 and n=4k+1=8h+1 prime. The exact independent swap choices and two-block signed cycle are stated in [proofs/EVEN-THEOREM.md](proofs/EVEN-THEOREM.md). Every such prescribed graph likewise has a decomposition into 2k+1 perfect factors and chromatic index exactly 2k+1.

The additional main endpoints in lean/EvenEPGActual.lean are EvenEPG.even_prime_prescribed_factors and EvenEPG.even_prime_prescribed_chromaticIndex. The latter includes a proper edge coloring of the actual graph edge set and a lower bound for every coloring. The five additional modules explicitly discharge all label and length conditions of a generic rainbow-key factorization theorem. A further dependent-swap extension is specified below; neither construction settles arbitrary S or composite n.

Prior work already proves the balanced family for even k, and the no-swap all-odd connection set is multiplier-isomorphic to a balanced graph. We claim the specified construction and its exact formal theorem, not novelty over every known graph class. The count of distinct connection sets in the even proof is a paper-level observation, not an isomorphism count.

### Dependent-swap extension

For the same even parameter k=2h and prime n=8h+1, certain further first-block swaps can be enabled provided their corresponding second-block partner is also swapped. The precise admissibility condition and construction are in [proofs/DEPENDENT-THEOREM.md](proofs/DEPENDENT-THEOREM.md).

The three extra Lean modules culminate in EvenEPG.even_prime_dependent_factors and EvenEPG.even_prime_dependent_chromaticIndex in lean/EvenEPGDependentActual.lean. They prove an actual one-factorization and exact chromatic index 4h+1 for every such dependent swap function. This includes the earlier independent-swap family. The separate paper-level counting argument shows the constructed connection-set family eventually exceeds the multiplier-balanced family from Theorem 7, including an exponential number of isomorphism classes outside that particular known family under the original squarefree isomorphism characterization. Three further modules, EvenEPGDependentDistinct, EvenEPGDependentCount and EvenEPGDependentCountClosed, formalize the exact finite cardinality of the family of literal connection sets and the Class-1 conclusion for **every** counted set. In particular, this is not just a count of parameter strings. The cardinality is 2^|F| × 2^(|B|−|D|) × 3^|D|, for the explicit index sets F, B, D in the proof note. The closed formula N(h)=2^(h−d) × 3^d, d=floor(h/3)−floor((2h+2)/9), and uniform N(h)>2^h × 2(8h) for h≥1000 are also formalized. See [proofs/COUNT-SCOPE.md](proofs/COUNT-SCOPE.md). The application of the latter to isomorphism classes uses the cited original squarefree isomorphism characterization and remains paper-level; Dirichlet’s theorem and asymptotic interpretation are also paper-level. No claim of absolute historical priority or of a solution for arbitrary S is made.

## A distinct prerequisite for composite orders

The module lean/CompositeOrbitSeparation.lean formalizes a general finite abelian-group auxiliary result, independently source-replayed with three standard-axiom checkpoints. For non-self-opposite representatives (d,e), suppose their undirected edge orbits are disjoint and a finite edge set (H) of odd cardinality lies in their union. Then some simultaneous translation of two specified representative edges puts exactly one of those translated edges in (H). The endpoints EPGOrbit.translated_orbit_injective, EPGOrbit.card_shifts_hit and EPGOrbit.odd_two_orbit_separating_shift establish translation injectivity, exact orbit-hit counts and separation. This auxiliary result is unconditional under its stated hypotheses; it does not supply a Hamilton decomposition by itself and does not extend the prime-order factorization endpoints above. No three-orbit separation claim is included.

### Conditional Hamilton-cycle assembly (without primality)

Four additional independently replayed modules, CompositeHamiltonPaths (6), CompositeHamiltonAssembly (3), CompositeHamiltonRotate (9) and CompositeHamiltonCyclicBridge (3), formalize the actual graph assembly when the needed spanning cycles and key edges are supplied. For k>=1 and n=4k+1, suppose each layer has k bijective cyclic enumerations whose unordered edge lists are duplicate-free in aggregate and cover the entire specified layer. Suppose an injective common key-support enumeration gives the alternating key pairs, and each designated key edge occurs in its corresponding cycle. Then EPGGeneral.composite_cyclicHamilton_factors and EPGGeneral.composite_cyclicHamilton_chromaticIndex establish a one-factorization and exact chromatic index 2k+1 of the actual extended Petersen graph. The rotation/reversal bridge turns a supplied cycle into a cut path at its key edge; alternating matching pieces and matching spokes assemble the factors. No primality assumption is used. The existence of such Hamilton decompositions, key assignment and a length-partition certificate for a particular composite modulus are not proved by these endpoints. The published degree-four Hamilton decomposition theorem and the composite-family deductions remain outside this Lean release. This is a conditional actual graph endpoint, not an unconditional composite-order solution or proof of the full conjecture.

## Formal evidence

See MODULES.txt for the dependency order and verification/checkpoint-count.txt for exact counts. verification/independent-receipts.tsv records source SHA-256, independently compiled artifact SHA-256, both log hashes, and the independent exit code per module. The full author and independently replayed logs are under verification/author and verification/neutral. CompositeHamiltonRotate also emits three deterministic non-warning tactic suggestions; the replay compares the complete raw logs and counts only named axiom reports. Their printed axiom dependencies are subsets of propext, Classical.choice and Quot.sound (or empty).

All **47 project modules (266 printed checkpoints)** were independently compiled from exact source. The original odd-family prefix of 31 modules also passed a **complete one-shot clean source replay**, with 170 standard-axiom or axiom-free checks, using a fresh temporary project build directory and pinned, previously prepared external Mathlib libraries. All 31 cold logs are byte-identical to both earlier author and independent logs; thirty cold artifact hashes match the historical independent artifacts, while OddEPGArithmetic has the same exact source and log and its cold artifact matches the original author artifact. See [verification/cold/RUN-REPORT.md](verification/cold/RUN-REPORT.md). The cold evidence is retained unchanged and applies only to the first 31 modules, not the sixteen added modules (eleven even-family/counting modules, one orbit-separation module and four conditional Hamilton-bridge modules). Those sixteen passed strict independent source-first replay from independently verified cold-prefix and newly independently verified dependencies, all author and independent logs and objects matching byte-for-byte. A new whole-project fresh rebuild of all 47 modules has not yet been performed. No compiled .olean or .ilean files are included; external dependency cache retrieval was not tested. Binary hashes are historical receipts, not a required reproducibility condition.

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

The key-factor splitting technique is due to Horák–Rosa (2005); the construction supplies explicit prescribed alternating-length families for odd and even parameters, not the unprescribed rainbow-cycle existence known from classical rho-labeling. See proofs/THEOREM.md, proofs/EVEN-THEOREM.md and proofs/DEPENDENT-THEOREM.md for references and limitations. AI assistance was used in developing and formalizing the proof; independent source replay is machine verification, not human referee certification.

## Licenses

Lean source and verification scripts: MIT. Mathematical exposition and documentation: CC BY 4.0. See LICENSE and LICENSE-PROOFS.md. Third-party dependencies retain their respective licenses.
