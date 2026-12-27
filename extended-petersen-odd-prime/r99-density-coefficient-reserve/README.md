# Full-period CRT reserve and exact exponent density

6 new modules / 23 strict independently replayed endpoints; 161 inherited modules / 846 inherited endpoints from pinned adjacent packages.

Let n=4k+1, D=∏_{p|n}p, A=∏_{p|n}(p−1), C=∏_{p|n}(p−2). All products use distinct prime factors. I(n) is the parity correction from R97.

**CompositeSafeRankResidues.safeResidues_card** proves exactly C eligible rank residues per radical period, using the Chinese remainder theorem. **CompositeDensityReserveFamily.density_reserve_family** uses all eligible residues in B=max(floor(k/(8D))−1,0) high-band periods. Assuming k≥32 and φ(n)≥2k+I(n), it produces exactly 2^L literal connection sets with chromatic index 2k+1, where L=min(B C, floor((φ(n)−2k−I(n))/2)). All graph steps are actual Lean theorems with only standard axioms.

**CompositeRadicalQuota.quota_density_lower** and **CompositeQuotaUpper.quota_density_upper** show that, for fixed support with A/D>1/2, the selected quota satisfies floor(nH/(32D))−2D ≤ L ≤ floor(nH/(32D))+1, H=min(C,8(2A−D)), once k≥D². Hence the leading binary exponent density of this construction is exactly H/(32D), not merely an arbitrary constant. The upper estimate applies to this explicit quota only, not all Class-1 graphs; **fixed_density_reserve_family** proves the corresponding graph-family lower bound.

Independent tests: 98 support masks, 380,010 residue positions and 9,228 full-block ranks; 3,408 qualifying moduli, 3,400 improved quotas compared with R98's one-residue construction. Actual n=2025 graph test checks the full quota of 9 switches rather than 2.

Scope: distinct literal connection sets, not nonisomorphic graph count. Classical CRT/BFM results and the prior Horák–Rosa prime balanced families are acknowledged, not claimed new. The sufficient matching criterion is not necessary for edge-colouring and the general EPG conjecture remains open. See the scope note. AI-assisted proofs and independent machine replay are not human peer review.

Replay with pinned adjacent prior packages and Mathlib; set LEAN_BIN and MATHLIB_PACKAGES then run ./replay.sh.
