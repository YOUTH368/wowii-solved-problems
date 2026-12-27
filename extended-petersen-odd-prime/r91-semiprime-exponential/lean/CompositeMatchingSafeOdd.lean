/- SPDX-License-Identifier: MIT -/
import CompositeParityMatchingEPG
import CompositeMatchingSafeEven

namespace CompositeMatchingSafeOdd
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral Finset
open CompositeParityMatchingEPG CompositeMatchingSafeEven CompositeOddPowerSafeSwaps
open MatchedRainbowEPG

/-- A switch is permitted only when both unswapped lengths avoid
the nonunits and every prescribed unit partner. -/
def OddMatchingSafeSwaps (k : ℕ) (P : ℕ → ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ i : Fin k, sw (order (slot i))=true →
    ∀ b : Bool, ¬MatchingProtected k P (slotDiff k order (fun _=>false) b i).val

theorem odd_matching_signed_closed (k : ℕ) (P : ℕ → ℕ)
    (hm : ParityMatching k P) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : OddMatchingSafeSwaps k P order sw) :
    ∀ b i, ¬(4*k+1).Coprime (slotDiff k order sw b i).val →
      ∃ j, (slotDiff k order sw b j).val=P (slotDiff k order sw b i).val := by
  intro b i hnu
  let a := (slotDiff k order sw b i).val
  change ¬(4*k+1).Coprime a at hnu
  have ha : a∈Finset.Icc 1 (2*k) := by
    have hv := (mem_positiveLengths_iff _).mp (slotDiff_mem sw ord b i)
    change 0<a ∧ 2*a<4*k+1 at hv
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hsi : sw (order (slot i))=false := by
    cases he : sw (order (slot i))
    · rfl
    · have heq := odd_slot_switch k order sw b i
      simp [he] at heq
      change ¬(4*k+1).Coprime (slotDiff k order sw b i).val at hnu
      rw [heq] at hnu
      exact False.elim ((hs i he (!b)) (Or.inl hnu))
  have hei := odd_slot_switch k order sw b i
  simp [hsi] at hei
  have haeq : a=(slotDiff k order (fun _=>false) b i).val := congrArg ZMod.val hei
  obtain ⟨hq,hpar⟩ := hm.rangeParity a ha hnu
  have hpar' : (P a)%2=(slotDiff k order (fun _=>false) b i).val%2 :=
    hpar.trans (congrArg (fun z : ℕ => z%2) haeq)
  obtain ⟨j,hj⟩ := order_default_same_parity_onto k order ord b i _ hq hpar'
  have hsj : sw (order (slot j))=false := by
    cases he : sw (order (slot j))
    · rfl
    · have hbad : MatchingProtected k P (slotDiff k order (fun _=>false) b j).val :=
        Or.inr ⟨a,ha,hnu,hj.symm⟩
      exact False.elim ((hs j he b) hbad)
  have hej := odd_slot_switch k order sw b j
  simp [hsj] at hej
  exact ⟨j,by rw [hej]; exact hj⟩

theorem matching_signed_order_chromaticIndex (k : ℕ) (hk : 0<k) (P : ℕ → ℕ)
    (hm : ParityMatching k P) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : OddMatchingSafeSwaps k P order sw)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order sw b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (slotDiff k order sw false))) (2*k+1) := by
  classical
  exact matched_rainbow_chromaticIndex k hk P (slotDiff k order sw)
    (odd_matching_signed_closed k P hm order sw ord hs) hm.unit hm.injective hm.pair
    (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey

/-- The switch-safe predicate can be checked entirely in the literal
pair ranks, independently of the auxiliary key ordering. -/
theorem matching_odd_order_safe_from_indices (k : ℕ) (P : ℕ → ℕ)
    (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : ∀ a, sw a=true → ¬MatchingProtected k P (2*a-1).toNat ∧
      ¬MatchingProtected k P (2*a).toNat) :
    OddMatchingSafeSwaps k P order sw := by
  intro i hi b
  let a := order (slot i)
  have ha := ord.mapsTo (slot_mem i)
  change a∈Set.Icc 1 (k:ℤ) at ha
  change sw a=true at hi
  obtain ⟨hOdd,hEven⟩ := hs a hi
  have hv (c : Bool) : ((slotDiff k order (fun _=>false) c i).val:ℤ)=
      lrLength (fun _=>false) c a := by
    obtain ⟨hl0,hl1⟩ := lrLength_bounds (fun _=>false) c ha
    unfold slotDiff
    change (((lrLength (fun _=>false) c a : ZMod (4*k+1))).val:ℤ)=_
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
    push_cast
    omega
  have hvo : ((slotDiff k order (fun _=>false) false i).val:ℤ)=2*a-1 := by
    simpa [lrLength,leftLength] using hv false
  have hve : ((slotDiff k order (fun _=>false) true i).val:ℤ)=2*a := by
    simpa [lrLength,rightLength] using hv true
  have hvo' : (slotDiff k order (fun _=>false) false i).val=(2*a-1).toNat := by omega
  have hve' : (slotDiff k order (fun _=>false) true i).val=(2*a).toNat := by omega
  cases b
  · rw [hvo']
    exact hOdd
  · rw [hve']
    exact hEven

theorem matching_safe_odd_from_indices (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (P : ℕ → ℕ) (hm : ParityMatching k P) (sw : ℤ → Bool)
    (hs : ∀ a, sw a=true → oddAllowed k a ∧
      ¬MatchingProtected k P (2*a-1).toNat ∧ ¬MatchingProtected k P (2*a).toNat) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm3 : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using (hs i hi).1
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    rw [←sideDiffs_eq_prescribed sw (aPairIndex_bij hk' hr)]
    apply matching_signed_order_chromaticIndex k (by omega) P hm
      (aPairIndex k r) sw (aPairIndex_bij hk' hr)
      (matching_odd_order_safe_from_indices k P _ sw (aPairIndex_bij hk' hr) (fun i hi => (hs i hi).2))
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm1 : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using (hs i hi).1
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    rw [←sideDiffs_eq_prescribed sw (bPairIndex_bij hk' hr)]
    apply matching_signed_order_chromaticIndex k (by omega) P hm
      (bPairIndex k r) sw (bPairIndex_bij hk' hr)
      (matching_odd_order_safe_from_indices k P _ sw (bPairIndex_bij hk' hr) (fun i hi => (hs i hi).2))
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

#print axioms odd_matching_signed_closed
#print axioms matching_signed_order_chromaticIndex
#print axioms matching_odd_order_safe_from_indices
#print axioms matching_safe_odd_from_indices
end CompositeMatchingSafeOdd
