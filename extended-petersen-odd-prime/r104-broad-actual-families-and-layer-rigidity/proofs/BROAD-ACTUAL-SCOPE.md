# R104 broad signed masks — actual graph results

Let n=4k+1. R102 used swaps only in the uppermost floor(k/16) adjacent rank blocks. This round removes the arbitrary high-band limitation for rank-preserving odd and upper-even templates, and handles lower-even swaps whose even lengths have shifted rank indices.

## Exact actual slot pairing for even k=2h

Number actual two-edge slots j=0,...,2h−1. Their odd rank is rho(j)=h+j+1 (j<h), and 2h−j (j≥h). The other choice of length is 2rho(j) in the high part; 2rho(j)−2 in the low part except closing slot even length 2h. Switching at rank rho(j) exchanges the two lengths between layers. Lower switches do not preserve rankwise pairs {2i−1,2i}; any proof treating them as such is invalid.

Instead partition actual slots into {2l,2l+1}, 0≤l<h. For arbitrary signed key slot lengths, any such pair jointly coprime with n in both layers yields an actual graph factorization, by R101's formal internal odd-cycle BFM specialization and keyed pair assembly. Fixed local rule:

- Two ordinary upper slots: same bits gap 2; mixed gaps 1 and 3. Bad iff 3|n and lower rank 2 mod 3.
- Two ordinary lower slots: analogous gaps; bad iff 3|n and upper rank 2 mod 3.
- If h odd, cross-boundary pair uses {4h−1,4h} and {2h−1,2h−2}. Upper even length is always a unit. Only potentially bad pair {4h−1,2h−2} has linear combination difference 3. Bad iff 3|n and bits differ.
- Closing paired slots are ranks 2,1. For h≥2 both switches forbidden by admissibility, giving {3,1} and {2,2h}, both compatible.

Since 3|8h+1 iff h≡1 mod 3, all three nonclosing bad cases are precisely l≡0 mod 3 and unequal bits. In particular when 3∤n every old prime-only dependent-admissible key works over arbitrary composite n.

Prior dependent key has independent free upper slots, free lower slots, and correlated upper/partner lower slots. The latter carry three states: both off, upper off/lower on, both on. Exact inventory count 2^(h−d) 3^d, d=⌊h/3⌋−⌊(2h+2)/9⌋. Odd-length membership recovers each swap bit. This extends prior prime-only family, not a new classical Cayley theorem.

When 3|n, entirely independent free slots form I_h=[⌊h/3⌋,⌊h/3⌋+h−1] with h members. Every nonclosing bad pair meeting I_h costs one Boolean degree of freedom (if one member free, both forced off; if both free, choose together). Count 2^(h−c) where c is number l≡0 mod3 for which {2l,2l+1} intersects I_h. Writing q=⌊h/3⌋, exact c=floor(2q/3)+1−floor((q+4)/6) (natural subtraction). For all h≥2, free_slot_actual_uniform_lower gives at least 2^(floor(5h/6)−1) literal Class-1 sets. Asymptotic exponent 5h/6+O(1); no claim it exhausts dependent masks.

## Odd parameter

Existing key has explicit pointwise oddAllowed restrictions. All rank-preserving masks satisfying R102 local gcd rule are valid, no upper-band assumption. For allowed rank set U (excluding rank1), good block ranks contribute individually, bad blocks one bit iff both their ranks in U. Exact count 2^(#good ranks in U + #fully allowed bad blocks), with bad meaning 3|n and lower rank 2 mod3. Exact combinatorial count of specified template, not all EPGs.

## Verification scope

Every published strict source/object/log checkpoint is enumerated by the final manifest. Drafts and finite checks are not formal proof. Earlier R103 finite standalone Python test test_dependent_slots.py: 16,608 masks matched fixed slot criterion; 30 actual dependent-mask factorization graphs, 2,478 perfect factors, 717,390 graph edges, 1,224 paired blocks including 29 both nonunit. Exact Lean checkpoints take precedence. No nonisomorphism claim except separately scoped quotient theorem under explicit multiplier/isomorphism hypotheses. No unrestricted conjecture result.

The actual graph conclusions are CompositeWideRankGraph (odd and upper-even rank-preserving families), CompositeDependentCompositeCount (full dependent no-three family), and CompositeFreeSlotActualFamily (independent free-slot family, exact three-divisible count and uniform lower bound). All use the internally formalized R101 odd cyclic BFM specialization, no extra BFM hypothesis.
