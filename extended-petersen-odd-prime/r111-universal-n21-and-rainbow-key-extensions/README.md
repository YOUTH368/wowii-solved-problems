# Beyond the earlier signed-key templates: n=21 universal and wider rainbow-key constructions

15 new modules / 73 independently strict replayed endpoints; 300 inherited modules / 1672 inherited endpoints.

R110 proved the full keyed layer completion at n=3q, q≥7 prime. R111 investigates how to construct keys rather than assuming the old prescribed masks. All Lean artifacts included here are identical under independent strict source, compiled object and log replay (only standard logical axioms, no sorry). The unrestricted EPG conjecture for arbitrary orders or connection sets remains open.

## An exact complete small order

At n=21 (k=5), **every** 5-element subset S of the 10 positive cyclic differences admits an actual full one-factorization of its extended Petersen graph, and its chromatic index is 11. This is not restricted to previous key templates. There are 252 such literal sets, not necessarily pairwise nonisomorphic. The explicit finite certificate collection is verified in the Lean kernel, expanded/checked for exact coverage of all balanced masks, converted to actual indexed cyclic keys, and combined with the general R110 graph transfer. Endpoints FiniteKeyBridge21.all_factors_21 and all_class1_21.

A separate self-contained computational verifier covers all 12,870 balanced literal partitions at n=33 (k=8), using 659 representative witnessed alternating keys and unit multiplication/complement expansion. This is an actual constructive computational certificate, not a universal Lean verification for n=33: only n=21 is included as a fully formalized unrestricted order. The included representative TSV files and verify_keys.py reproduce both finite checks without external packages; C++ search source is included for transparency.

## Explicit consecutive-anchor keys outside earlier templates

Choose 0≤r<s≤k with closure lengths p=2r+1 and t=2s, assuming t−p=k−1 or p+t=3k+2. Remove p,t from [1,2k], and pair the remaining consecutive lengths. Place even-indexed key vertices at 0,1,…,k−1. Every regular pair (l,l+1) contributes a −l,+(l+1) segment; the last pair closes at the chosen distinct midpoint. Independent regular middle reflections are permitted under the explicit local admissibility condition (switched midpoint ≥k, and unequal to the closing midpoint). Monotone/disjoint ranges for the even anchors, selected midpoints and unselected midpoints prove injectivity, and all folded directions occur exactly once. These are genuine new key constructions, not merely arithmetic changes in old compatible-slot grouping.

The checked ConsecutiveAnchorSwapGraph.swap_semiprime_factors / swap_semiprime_class1 endpoints turn these keys into actual graph results at n=3q via R110.

The base anchor endpoints also prove a natural new literal family: at even k=2h use r=0,s=h. The resulting S omits direction 3, whereas every member of the former dependentChoiceFamily contains 3. The two families are literally disjoint; this is not an assertion of distinct isomorphism classes.

The high-swap count in the accompanying construction note remains a paper-level refinement unless its final module is listed in the exact manifest.

Independent finite regressions: 47,250 no-swap keys, 31,500,750 key edges; 16,230 high-swap masks, 16,039,880 key edges. These tests are not substitutes for Lean proofs.

## Broader equal-support key interface

Horák and Rosa's key-factor method uses two complementary rainbow matchings with the same 2k-vertex support, not necessarily a single alternating cycle. This known conceptual weakening motivates the formal construction here: independent per-layer support bijections determine distinct key endpoints; their cut Hamilton paths and common-hole perfect matchings are assembled into an exact graph cover. The checked lower EqualSupportKeyPaths/Assembly/Cyclic modules establish the underlying path and edge-cover transfer.

The final independently replayed EqualSupportKeyTransfer.semiprime_equal_support_factors endpoint proves actual Class-1 factorization via R110 whenever such equal-support rainbow key data are supplied. This accepts multicycle keys, not just the previous single-cycle interface.

EqualSupportMatching additionally represents two actual equal-support rainbow matchings as that indexed key interface and proves the same actual semiprime factorization directly.

This is an alignment of the formal interface with the original key method, not a proof that an equal-support key exists for every partition. Prior art and limitations are recorded separately.

## Generic square flips of cyclic rainbow keys

Replace any vertex x with neighbors u,v by u+v−x modulo n, provided this new vertex was unused. The two oriented steps exchange, so the underlying signed-step multiset and full rainbow condition are preserved, while one left/right length pair is exchanged. The former vertex becomes unused, making the move reversible. This rule is exact and independently replayed in SquareFlipKey.

SquareFlipGraph also proves the raw cyclic key and its reflected version give exact actual EPG factors at n=3q via R110.

OddDefaultFresh proves both odd default integer label patterns admit the boundary reflection with a fresh vertex at k+2r−3.

The full default-seed reflection wrapper is pending beyond the checked modules listed here; the argument is recorded in the scope note.

The bundled BFS reaches every literal partition for k=2,3,4,5,6, using only local square flips of a canonical key. This is finite evidence, not an unrestricted connectivity proof: the signed step multiset is invariant under each flip and may restrict reachability. No assertion is made for arbitrary large partitions.

No human peer review, unconditional priority claim, or general conjecture claim. All exact count and factorization statements concern literal connection sets unless explicitly stated otherwise. Public replay uses pinned adjacent packages and Mathlib; provide LEAN_BIN and MATHLIB_PACKAGES, then run the repository replay script.
