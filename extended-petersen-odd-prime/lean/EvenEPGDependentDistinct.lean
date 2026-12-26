/- SPDX-License-Identifier: MIT -/
import EvenEPGDependentActual
set_option warningAsError true
namespace EvenEPG
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral

theorem int_left_odd_iff {h i : ℤ} (sw : ℤ → Bool) (hh : 1 ≤ h)
    (hi : 1 ≤ i) (hu : i ≤ 2*h) :
    (∃ j, 0 ≤ j ∧ j < 2*h ∧ slotInt h sw false j=2*i-1) ↔ sw i=false := by
  constructor
  · rintro ⟨j,hj,hju,he⟩
    unfold slotInt at he
    by_cases hs : false=sw (pairIndex h j)
    · rw [if_pos hs,oddLen] at he
      have hEq : pairIndex h j=i := by omega
      rw [hEq] at hs
      exact hs.symm
    · rw [if_neg hs,evenLen] at he
      omega
  · intro hs
    obtain ⟨j,hj,hju,he⟩ := pairIndex_surj hh hi hu
    refine ⟨j,hj,hju,?_⟩
    rw [slotInt,he,if_pos hs.symm,oddLen,he]

variable (h : ℕ) [Fact (4*(2*h)+1).Prime]

/-- Membership of an odd length detects its own swap bit. -/
theorem odd_length_mem_prescribed_iff (sw : ℤ → Bool) (hh : 1 ≤ h)
    {i : ℤ} (hi : 1 ≤ i) (hu : i ≤ 2*(h:ℤ)) :
    ((2*i-1:ℤ):ZMod (4*(2*h)+1)) ∈ prescribedEvenLengths h sw ↔ sw i=false := by
  classical
  have hh' : 1≤(h:ℤ) := by exact_mod_cast hh
  rw [← int_left_odd_iff sw hh' hi hu]
  unfold prescribedEvenLengths slotLengthSet
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,he⟩
    have hj : (j.val:ℤ)<2*(h:ℤ) := by exact_mod_cast j.isLt
    have hj0 : 0≤(j.val:ℤ) := by positivity
    refine ⟨j.val,hj0,hj,?_⟩
    apply intLength_cast_inj (k:=2*h) _ _ he
    · have := slotInt_bounds sw false hh' hj0 hj
      push_cast
      exact ⟨this.1,by omega⟩
    · push_cast
      exact ⟨by omega,by omega⟩
  · rintro ⟨j,hj,hju,he⟩
    let q : Fin (2*h) := ⟨j.toNat,by omega⟩
    refine ⟨q,?_⟩
    change ((slotInt (h:ℤ) sw false (q.val:ℤ)):ZMod (4*(2*h)+1)) = _
    have hq : (q.val:ℤ)=j := by dsimp [q]; omega
    rw [hq,he]

/-- Distinct admissible swap functions produce distinct actual connection sets. -/
theorem prescribedEvenLengths_inj_dep (hh : 1 ≤ h) {sw tw : ℤ → Bool}
    (ha : admissibleDependent h sw) (hb : admissibleDependent h tw)
    (he : prescribedEvenLengths h sw = prescribedEvenLengths h tw) : sw=tw := by
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ 2*(h:ℤ)
  · have hs := odd_length_mem_prescribed_iff h sw hh hi.1 hi.2
    have ht := odd_length_mem_prescribed_iff h tw hh hi.1 hi.2
    rw [he] at hs
    cases h1 : sw i <;> cases h2 : tw i <;> simp_all
  · cases hs : sw i <;> cases ht : tw i <;> try rfl
    · have htmp := hb i ht
      rcases htmp with h1|h1 <;> omega
    · have htmp := ha i hs
      rcases htmp with h1|h1 <;> omega

#print axioms int_left_odd_iff
#print axioms odd_length_mem_prescribed_iff
#print axioms prescribedEvenLengths_inj_dep
end EvenEPG
