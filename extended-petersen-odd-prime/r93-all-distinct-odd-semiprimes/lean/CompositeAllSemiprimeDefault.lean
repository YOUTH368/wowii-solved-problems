/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowAssembly
import CompositeThreeRowSecond

namespace CompositeAllSemiprimeDefault
open EPGHole EPGOrbit EPGGraph EPGGeneral CompositeUnitNormalize CompositeParityMatchingEPG
open CompositeThreeSemiprimeEPG CompositeThreeRowAssembly CompositeThreeRowSecond

/-- Explicit Hamilton pair on the directions 3c and 1, where the
three rows each have q vertices. Primality of q is not needed. -/
theorem three_row_pair (k q c : ℕ) (hn : 4*k+1=3*q)
    (hq : 7≤q) (hc : 0<c) (hcq : 2*c<q) (hcop : q.Coprime c) :
    PairDecomp k ((3*c:ℕ):ZMod (4*k+1)) 1 := by
  exact three_row_pair_assembly k q c hn hc hcq (threeD k q c)
    (threeD_bijective k q c hn hq hcop) (threeD_edge_class k q c hn hq hcop)

theorem three_row_at (k q : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q) :
    ThreeRowAt k q := by
  intro c hc hcq hcop
  exact three_row_pair k q c hn hq hc hcq hcop

/-- For every prime q≥7, actual decomposition of any legitimate pair
containing a unit at modulus 3q=4k+1. -/
theorem three_prime_one_unit (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq7 : 7≤q) : OneUnitAt k :=
  one_unit_from_normalized (three_normalized_nonunit k q hn hq hq7 (three_row_at k q hn hq7))

theorem three_prime_default (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq3 : 3<q) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  have hq7 : 7≤q := by
    by_contra! h
    interval_cases q <;> omega
  exact three_semiprime_default_from_rows k q hn hq hq3 (three_row_at k q hn hq7)

/-- All distinct odd prime products n=pq=4k+1, without the earlier
p≥5 restriction or any auxiliary pairing or BFM assumption. The
connection set is the literal positive odd folded-length set. -/
theorem all_semiprime_default (k p q : ℕ) (hn : 4*k+1=p*q)
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3≤p) (hpq : p<q) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  apply all_semiprime_default_from_rows k p q hn hp hq hp3 hpq
  intro h
  subst p
  have hq7 : 7≤q := by
    by_contra! h
    interval_cases q <;> omega
  exact three_row_at k q hn hq7

#print axioms three_row_pair
#print axioms three_row_at
#print axioms three_prime_one_unit
#print axioms three_prime_default
#print axioms all_semiprime_default
end CompositeAllSemiprimeDefault
