# Neutral source-first review: actual exceptional singleton cap

For fixed prime p among P4, the predicate heavyOrDiv(p,a) means weight(a)≥2 or p divides a. This covers all multitype supports and exactly the singleton class {p}; the two categories are disjoint. The predicate is periodic with period 5005 because the weight is periodic and p|5005.

Independent CRT arithmetic: there are 397 multitype residues in a period, and exactly singleton {p} has ∏_{u∈P4\{p}}(u−1) residues. These sum to 1117,877,685,637 for p=5,7,11,13. The zero residue is always among multis and is the only self-negating residue modulo the odd period, so the positive half contains 558,438,342,318 respectively. Over n=5005 t, odd t=2q+1, the corresponding full folded counts are half of (count_period*t−1). The maximum is therefore attained at p=5. All eight finite concrete base counts are kernel-decided, with general expansion by periodicity. This agrees with independent CRT and exact interval enumeration.

For an arbitrary actual k-element subset X of the folded interval, the disjoint union of L={a∈X:support={p}} and M={a∈X:|support|≥2} lies in that full folded predicate. So 2(L.card+M.card)≤1117t−1≤k−eps, since k=(5005t−1)/4≥1117t and eps≤1. For p∉P4, L is empty, and the analogous multitype bound 397t−1≤k−eps suffices. This provides precisely the residual cap premise for all p∈ℕ rather than only P4. No extra-prime premise needed for fixed-P counts; true modulus prime support interpretation requires exactly P4 separately.

Independent Python supplemental test recomputed CRT and actual folded counts at nine odd multipliers, with 64 count/inequality checks passing. See independent_cap.py/log.

**PASS.** Strict Lean 4.33.1 isolated source replay using independently source-rebuilt Count and SupportBridge. Eleven new endpoints: eight base finite counts axiom-free, three remaining only standard axioms. Author/neutral source SHA256 `639b0cf1f7efc774d4155b536ecb219dea64f55aad58757ee4c2c7dad0c36566`, compiled object `405fdee2b7a1d0f650ab6e540ea8c0b9f5a3aabbb918c91179a5f300bae57f60`, log `bc124cfb2695ef687474abfd44037fa9556915daed8a86022f3dada921e59864` all byte-match. See neutral.sha256/log.
