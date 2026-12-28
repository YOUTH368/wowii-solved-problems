/- SPDX-License-Identifier: MIT -/
import ConsecutiveAnchorArithmetic
import SemiprimeKeyedGraph
import CompositeDependentChoiceCount

namespace ConsecutiveAnchorGraph
open Finset EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open ConsecutiveAnchorArithmetic SemiprimeKeyedGraph CompositeDependentChoiceCount EvenEPG
abbrev V (k : ℕ) := ZMod (4*k+1)

def anchorDiff (k : ℕ) (r s : ℤ) (b : Bool) (i : Fin k) : V k :=
  cutLength k r s b i.val

def anchorLayer (k : ℕ) (r s : ℤ) : Finset (V k) :=
  slotLengthSet (anchorDiff k r s false)

theorem anchor_key (k : ℕ) (r s : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hk : 2≤k) (hc : Closing k r s) :
    Function.Injective (fun p : Bool×Fin k=>anchorDiff k r s p.1 p.2) ∧
    (∀ b i,anchorDiff k r s b i∈positiveLengths (4*k+1)) ∧
    (∀ a∈positiveLengths (4*k+1),∃ b i,anchorDiff k r s b i=a) ∧
    Function.Injective (zLabel k (cutLabel k r s)) ∧
    ∀ b i,s((pairForSide (zLabel k (cutLabel k r s)) b i).1,
      (pairForSide (zLabel k (cutLabel k r s)) b i).2)∈edgeOrbit (anchorDiff k r s b i) := by
  have hk' : (2:ℤ)≤k := by exact_mod_cast hk
  have hob (i : Fin k) : (i.val:ℤ)<(k:ℤ) := by exact_mod_cast i.isLt
  have hnon (i : Fin k) : (0:ℤ) ≤ i.val := by positivity
  have hlen b i := cutLength_bounds k r s i.val hr hrs hs (hnon i) (hob i) b
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hh := intLength_cast_inj (hlen b i) (hlen c j) he
    obtain ⟨hb,hj⟩ := cutLength_inj k r s i.val j.val hrs (hnon i) (hob i) (hnon j) (hob j) b c hh
    exact Prod.ext hb (Fin.ext (by exact_mod_cast hj))
  · intro b i
    exact intLength_mem_pos (hlen b i)
  · intro a ha
    have hval := (mem_positiveLengths_iff a).mp ha
    have hb : (a.val:ℤ)∈Set.Icc 1 (2*(k:ℤ)) := ⟨by omega,by omega⟩
    obtain ⟨b,j,hj0,hj1,he⟩ := cutLength_surj k r s _ hr hrs hs hb
    let i : Fin k := ⟨j.toNat,by omega⟩
    refine ⟨b,i,?_⟩
    change ((cutLength k r s b (i.val:ℤ)):V k)=a
    have hij : (i.val:ℤ)=j := by dsimp [i]; omega
    rw [hij,he,Int.cast_natCast,ZMod.natCast_zmod_val]
  · exact zLabel_injective _ (fun t ht htk=>cutLabel_bounds k r s t hr hrs hs hk' hc ht htk)
      (fun t u ht htu hu=>cutLabel_inj k r s t u hr hrs hs hk' hc ht htu hu)
  · intro b i
    cases b
    · exact zLabel_left_orbit (cutLabel k r s) i _ (cutLeft k r s i.val hr hrs hs hk' hc (hnon i) (hob i))
    · exact zLabel_right_orbit (cutLabel k r s) i _ (cutRight k r s i.val hr hrs hs hk' hc (hnon i) (hob i))

theorem anchor_semiprime_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r s : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hc : Closing k r s) :
    HasFactors (extendedPetersen (anchorLayer k r s)) (2*k+1) := by
  obtain ⟨hi,hm,ho,hf,hkey⟩ := anchor_key k r s hr hrs hs (by omega) hc
  exact semiprime_rainbow_factors k q hq hq7 hn (anchorDiff k r s) hi hm ho (zLabel k (cutLabel k r s)) hf hkey

theorem anchor_semiprime_class1 (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (r s : ℤ) (hr : 0≤r) (hrs : r<s) (hs : s≤k)
    (hc : Closing k r s) :
    HasChromaticIndex (extendedPetersen (anchorLayer k r s)) (2*k+1) := by
  classical
  exact hasFactors_chromaticIndex _ (anchor_semiprime_factors k q hq hq7 hn r s hr hrs hs hc)

/-- This unbounded family is literally outside the former even dependent
choice masks: all those masks contain direction 3. -/
theorem old_even_three (h : ℕ) (hh : 2≤h) (R : Finset (V (2*h)))
    (hR : R∈dependentChoiceFamily h) : (3:V (2*h))∈R := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hR
  have ha := choiceSwap_admissible (h:ℤ) p
  have hf : choiceSwap (h:ℤ) p 2=false := by
    cases he : choiceSwap (h:ℤ) p 2
    · rfl
    · rcases ha 2 he with hh'|hh' <;> omega
  have hm := (odd_length_mem_slots_iff h (choiceSwap (h:ℤ) p) (by omega) (i:=2)
      (by omega) (by omega)).mpr hf
  norm_num at hm ⊢
  exact hm

theorem anchor_even_no_three (h : ℕ) (hh : 2≤h) :
    (3:V (2*h))∉anchorLayer (2*h) 0 h := by
  intro hm
  unfold anchorLayer slotLengthSet at hm
  obtain ⟨i,_,he⟩ := mem_image.mp hm
  have hj : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hb := cutLength_bounds (2*h:ℕ) 0 h i.val (by omega) (by omega) (by omega) (by positivity) (by exact_mod_cast i.isLt) false
  have h3 : (3:ℤ)∈Set.Icc 1 (2*((2*h:ℕ):ℤ)) := by
    constructor
    · norm_num
    · push_cast
      omega
  have he' : cutLength ((2*h:ℕ):ℤ) 0 h false i.val=3 :=
    intLength_cast_inj hb h3 (by simpa [anchorDiff] using he)
  unfold cutLength lower at he'
  simp only [Bool.false_eq_true,if_false,add_zero] at he'
  split at he' <;> try omega

theorem anchor_even_new (h : ℕ) (hh : 2≤h) :
    anchorLayer (2*h) 0 h∉dependentChoiceFamily h := by
  intro hR
  exact anchor_even_no_three h hh (old_even_three h hh _ hR)

theorem semiprime_even_new (h q : ℕ) (hq : q.Prime) (hq7 : 7≤q) (hh : 2≤h)
    (hn : 4*(2*h)+1=3*q) :
    HasChromaticIndex (extendedPetersen (anchorLayer (2*h) 0 h)) (2*(2*h)+1) ∧
      anchorLayer (2*h) 0 h∉dependentChoiceFamily h := by
  refine ⟨anchor_semiprime_class1 (2*h) q hq hq7 hn 0 h (by omega) (by omega) (by omega) ?_,
      anchor_even_new h hh⟩
  unfold Closing
  left
  push_cast
  omega

#print axioms anchor_key
#print axioms anchor_semiprime_factors
#print axioms anchor_semiprime_class1
#print axioms old_even_three
#print axioms anchor_even_no_three
#print axioms anchor_even_new
#print axioms semiprime_even_new
end ConsecutiveAnchorGraph
