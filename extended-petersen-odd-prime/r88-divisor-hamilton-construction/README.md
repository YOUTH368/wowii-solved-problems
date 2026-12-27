# Explicit infinite divisor-direction Hamilton decomposition

R88 adds **10 new Lean modules / 46 new independently verified checkpoints** with 77 historical dependency modules / 421 historical checks included for reproducibility. All newly included source, author and independent replay logs matched; standard Lean logical axioms only (or none).

Let n=4k+1=A*M, A,M≥3. The two Hamilton cycles of the actual undirected cyclic graph with directions A and 1 are given by explicit closed formulas (a row snake and its complement). Their vertex maps are bijective, their actual unordered edge sets disjoint, and their union exactly the two length orbits. The theorem CompositeDivisorPair.divisor_pair_decomposition_auto needs no external BFM premise. Unit multiplication extends to every pair (A*u,u) for u a unit. The general normalized nonunit direction a=A*v may have a nontrivial twist; its full Hamilton decomposition is not formalized here.

The result is a constructive special case of the known Bermond–Favaron–Mahéo theorem (JCTB 46 (1989), pp. 142–153, DOI 10.1016/0095-8956(89)90040-3). It is not a historically new general Hamilton decomposition theorem. The new mathematical proof artifact is the exact formula and verified graph construction, which permits removing an external premise in particular EPG families.


**Prime-square family:** for every odd prime p, n=p², the extended Petersen graph XP(2n,S) with S the odd positive folded lengths has exact chromatic index 2k+1 where k=(n-1)/4. In a layer closed under a→a/p for nonunit a, pair each nonunit a=p*v with its distinct unit quotient v. The divisor snake scaled by v handles those blocks; all remaining units are individual Hamilton cycles. The actual default even-key construction supplies the alternating rainbow key and verifies division closure on both sides. All hypotheses of the earlier graph factorization are thus discharged for this infinite family, without an external BFM assumption. This is a partial infinite class, not the general Horák–Rosa conjecture.
The included SquareKeyedLayer theorem also handles any division-closed prime-square layer without an external BFM assumption.
The SquareEPG theorem converts those actual layers into exact graph factorization under an explicit correct alternating rainbow key.
The additional three-torsion theorem reduces nonzero 3-torsion directions paired with a unit to the verified divisor formula.

All statements are scoped to the actual source endpoints. No unsupported priority claim is made for other published or private research. Sources and exact author/neutral logs are provided. Reproduction uses Lean 4.33.1 and pinned prebuilt Mathlib dependencies; set LEAN_BIN and MATHLIB_PACKAGES as in replay.sh.
