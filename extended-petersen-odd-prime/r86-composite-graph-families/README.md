# Extended Petersen graphs: composite-modulus signed families

R86 adds **6 new Lean modules / 33 newly checked endpoints**, with 56 inherited modules / 329 historical checks included for reproducibility. The previous R85 arithmetic grouping theorem is now used to obtain actual graph 1-factorizations rather than only finite number-theoretic pairings.

Let n=4k+1. If n has at most four distinct prime divisors and all are at least 5, the two layers can be grouped into coprime pairs of lengths, plus one coprime singleton when k is odd. Applying the published Bermond–Favaron–Mahéo Hamilton decomposition theorem to each connected 4-regular cyclic Cayley block, then translating the two cycles jointly, yields the required separate designated key edges. Combining the layers gives exact chromatic index 2k+1 for any valid alternating rainbow key. The three previously constructed signed families (wide odd swaps; even independent swaps; even dependent swaps) have their key premises discharged by the existing arithmetic constructions, so the composite extension applies to those actual graphs.

**Scope:** the cited BFM theorem is an explicit hypothesis BFMAt k in Lean, not an axiom declaration or a theorem proved inside this package. The published BFM theorem supplies the paper-level premise; its internal proof is not formalized here. The unrestricted Horák–Rosa conjecture for arbitrary connection set S remains open in this work. The original Petersen graph (k=1) has no such key. No priority claim is made for privately developed or unknown results.

Principal endpoints in CompositeSignedFamilies.lean:
- odd_four_prime_prescribed_chromaticIndex
- even_four_prime_independent_chromaticIndex
- even_four_prime_dependent_chromaticIndex

Generic: CompositeFourPrimeEPG.four_prime_rainbow_chromaticIndex. See proof notes for exact hypotheses and citations.

Replay with Lean 4.33.1 and prebuilt pinned Mathlib dependencies: LEAN_BIN=/path/to/lean MATHLIB_PACKAGES=/path/to/.lake/packages ./replay.sh. Standard axiom logs and independent replay included; tests are supplementary finite checks.
