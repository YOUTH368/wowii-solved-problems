/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorSwaps
import SemiprimeKeyedGraph

namespace ConsecutiveAnchorSwapGraph
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open ConsecutiveAnchorArithmetic ConsecutiveAnchorSwaps SemiprimeKeyedGraph
abbrev V (k : ℕ) := ZMod (4*k+1)

def swapDiff (k : ℕ) (r s : ℤ) (sw : ℤ→Bool) (b : Bool) (i : Fin k) : V k :=
  swapLength k r s sw b i.val

def swapLayer (k : ℕ) (r s : ℤ) (sw : ℤ→Bool) : Finset (V k) :=
  slotLengthSet (swapDiff k r s sw false)

theorem swap_key (k : ℕ) (r s : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) (hlegal : Legal k r s sw) :
    Function.Injective (fun p : Bool×Fin k=>swapDiff k r s sw p.1 p.2) ∧
    (∀ b i,swapDiff k r s sw b i∈positiveLengths (4*k+1)) ∧
    (∀ a∈positiveLengths (4*k+1),∃ b i,swapDiff k r s sw b i=a) ∧
    Function.Injective (zLabel k (swapLabel k r s sw)) ∧
    ∀ b i,s((pairForSide (zLabel k (swapLabel k r s sw)) b i).1,
      (pairForSide (zLabel k (swapLabel k r s sw)) b i).2)∈edgeOrbit (swapDiff k r s sw b i) := by
  have hk' : (2:ℤ)≤k := by exact_mod_cast hk
  have hob (i : Fin k) : (i.val:ℤ)<(k:ℤ) := by exact_mod_cast i.isLt
  have hnon (i : Fin k) : (0:ℤ) ≤ i.val := by positivity
  have hlen b i := swapLength_bounds k r s i.val sw hr hrs hs (hnon i) (hob i) b
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hh := intLength_cast_inj (hlen b i) (hlen c j) he
    obtain ⟨hb,hj⟩ := swapLength_inj k r s i.val j.val sw hrs (hnon i) (hob i) (hnon j) (hob j) b c hh
    exact Prod.ext hb (Fin.ext (by exact_mod_cast hj))
  · intro b i
    exact intLength_mem_pos (hlen b i)
  · intro a ha
    have hval := (mem_positiveLengths_iff a).mp ha
    have hb : (a.val:ℤ)∈Set.Icc 1 (2*(k:ℤ)) := ⟨by omega,by omega⟩
    obtain ⟨b,j,hj0,hj1,he⟩ := swapLength_surj k r s _ sw hr hrs hs hb
    let i : Fin k := ⟨j.toNat,by omega⟩
    refine ⟨b,i,?_⟩
    change ((swapLength k r s sw b (i.val:ℤ)):V k)=a
    have hij : (i.val:ℤ)=j := by dsimp [i]; omega
    rw [hij,he,Int.cast_natCast,ZMod.natCast_zmod_val]
  · exact zLabel_injective _ (fun t ht htk=>swapLabel_bounds k r s t sw hr hrs hs hk' hc hlegal ht htk)
      (fun t u ht htu hu=>swapLabel_inj k r s t u sw hr hrs hs hk' hc hlegal ht htu hu)
  · intro b i
    cases b
    · exact zLabel_left_orbit (swapLabel k r s sw) i _ (swapLeft k r s i.val sw hr hrs hs hk' hc hlegal (hnon i) (hob i))
    · exact zLabel_right_orbit (swapLabel k r s sw) i _ (swapRight k r s i.val sw hr hrs hs hk' hc hlegal (hnon i) (hob i))

theorem swap_semiprime_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r s : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hc : Closing k r s) (hlegal : Legal k r s sw) :
    HasFactors (extendedPetersen (swapLayer k r s sw)) (2*k+1) := by
  obtain ⟨hi,hm,ho,hf,hkey⟩ := swap_key k r s sw hr hrs hs (by omega) hc hlegal
  exact semiprime_rainbow_factors k q hq hq7 hn (swapDiff k r s sw) hi hm ho (zLabel k (swapLabel k r s sw)) hf hkey

theorem swap_semiprime_class1 (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r s : ℤ) (sw : ℤ→Bool) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hc : Closing k r s) (hlegal : Legal k r s sw) :
    HasChromaticIndex (extendedPetersen (swapLayer k r s sw)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (swap_semiprime_factors k q hq hq7 hn r s sw hr hrs hs hc hlegal)

#print axioms swap_key
#print axioms swap_semiprime_factors
#print axioms swap_semiprime_class1
end ConsecutiveAnchorSwapGraph
