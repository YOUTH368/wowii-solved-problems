/- SPDX-License-Identifier: MIT -/
import CompositeParityMatchingEPG
import CompositePowerSafeSwaps

namespace CompositeMatchingSafeEven
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG Finset
open CompositeDefaultEvenKey CompositeSignedEvenKey CompositePowerPairBridge CompositeSafeSwapCount
open CompositeParityMatchingEPG MatchedRainbowEPG

/-- A length is protected if it is a nonunit or is the image of a
positive folded nonunit under the designated matching. -/
def MatchingProtected (k : ℕ) (P : ℕ→ℕ) (a : ℕ) : Prop :=
  ¬(4*k+1).Coprime a ∨ ∃ x∈Finset.Icc 1 (2*k), ¬(4*k+1).Coprime x ∧ P x=a

theorem not_protected_iff (k : ℕ) (P : ℕ→ℕ) (a : ℕ) :
    ¬MatchingProtected k P a ↔
      (4*k+1).Coprime a ∧ ∀ x∈Finset.Icc 1 (2*k), ¬(4*k+1).Coprime x → P x≠a := by
  classical
  simp [MatchingProtected]

def MatchingSafeEven (h : ℕ) (P : ℕ→ℕ) (sw : ℤ→Bool) : Prop :=
  ∀ i : Fin (2*h), sw (pairIndex h i.val)=true →
    ∀ b : Bool, ¬MatchingProtected (2*h) P (defaultEvenDiff h b i).val

theorem matching_safe_even_closed (h : ℕ) (P : ℕ→ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (hm : ParityMatching (2*h) P) (hs : MatchingSafeEven h P sw) :
    ∀ b i, ¬(4*(2*h)+1).Coprime (signedEvenDiff h sw b i).val →
      ∃ j, (signedEvenDiff h sw b j).val=P (signedEvenDiff h sw b i).val := by
  intro b i hnu
  let a := (signedEvenDiff h sw b i).val
  change ¬(4*(2*h)+1).Coprime a at hnu
  have ha : a∈Finset.Icc 1 (2*(2*h)) := by
    have hv := (mem_positiveLengths_iff _).mp (signedEvenDiff_positive h sw hh b i)
    change 0<a ∧ 2*a<4*(2*h)+1 at hv
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hsi : sw (pairIndex h i.val)=false := by
    cases he : sw (pairIndex h i.val)
    · rfl
    · have heq := signedEvenDiff_switch h sw b i
      simp [he] at heq
      have haEq : a=(defaultEvenDiff h (!b) i).val := congrArg ZMod.val heq
      rw [haEq] at hnu
      exact False.elim (hs i he (!b) (Or.inl hnu))
  have hei := signedEvenDiff_switch h sw b i
  simp [hsi] at hei
  obtain ⟨hq,hpar⟩ := hm.rangeParity a ha hnu
  have haeq : a=(defaultEvenDiff h b i).val := congrArg ZMod.val hei
  have hpar' : (P a)%2=(defaultEvenDiff h b i).val%2 :=
    hpar.trans (congrArg (fun z : ℕ => z%2) haeq)
  obtain ⟨j,hj⟩ := defaultEven_same_parity_onto h hh b i _ hq hpar'
  have hsj : sw (pairIndex h j.val)=false := by
    cases he : sw (pairIndex h j.val)
    · rfl
    · apply False.elim
      exact hs j he b (Or.inr ⟨a,ha,hnu,hj.symm⟩)
  have hej := signedEvenDiff_switch h sw b j
  simp [hsj] at hej
  exact ⟨j,by rw [hej]; exact hj⟩

theorem matching_safe_even_chromaticIndex (h : ℕ) (P : ℕ→ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (hm : ParityMatching (2*h) P) (had : admissible h sw) (hs : MatchingSafeEven h P sw) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  classical
  exact matched_rainbow_chromaticIndex (2*h) (by omega) P (signedEvenDiff h sw)
    (matching_safe_even_closed h P sw hh hm hs) hm.unit hm.injective hm.pair
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (signedEvenLabel_injective h sw hh had) (signedEven_key h sw hh had)

theorem matching_even_indices_safe (h : ℕ) (P : ℕ→ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (hs : ∀ a : ℤ, sw a=true →
      0 ≤ a ∧ h < a.toNat ∧ a.toNat ≤ 2*h ∧ 4*h+1 ≤ 3*a.toNat ∧
        ¬MatchingProtected (2*h) P (2*a.toNat-1) ∧
        ¬MatchingProtected (2*h) P (2*a.toNat)) :
    admissible h sw ∧ MatchingSafeEven h P sw := by
  constructor
  · intro a ha
    obtain ⟨ha0,ha1,ha2,ha3,_,_⟩ := hs a ha
    left
    omega
  · intro i hi b
    let a := (pairIndex h i.val).toNat
    have hai : (a:ℤ)=pairIndex h i.val := by
      dsimp [a]
      have h0 := (hs _ hi).1
      omega
    obtain ⟨_,ha1,_,_,hdOdd,hdEven⟩ := hs (pairIndex h i.val) hi
    change h<a at ha1
    change ¬MatchingProtected (2*h) P (2*a-1) at hdOdd
    change ¬MatchingProtected (2*h) P (2*a) at hdEven
    have hi0 : (i.val:ℤ)<(h:ℤ) := by
      by_contra! hle
      rw [pairIndex,if_neg (by omega)] at hai
      omega
    have hOdd := defaultEvenDiff_val h hh false i
    have hEven := defaultEvenDiff_val h hh true i
    rw [slotInt,if_pos rfl,oddLen,←hai] at hOdd
    rw [slotInt,if_neg (by decide : true ≠ false),evenLen,evenIndex,if_pos hi0,←hai] at hEven
    have hOddN : (defaultEvenDiff h false i).val=2*a-1 := by omega
    have hEvenN : (defaultEvenDiff h true i).val=2*a := by omega
    cases b
    · rwa [hOddN]
    · rwa [hEvenN]

theorem matching_safe_even_from_indices (h : ℕ) (P : ℕ→ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (hm : ParityMatching (2*h) P)
    (hs : ∀ a : ℤ, sw a=true →
      0 ≤ a ∧ h < a.toNat ∧ a.toNat ≤ 2*h ∧ 4*h+1 ≤ 3*a.toNat ∧
        ¬MatchingProtected (2*h) P (2*a.toNat-1) ∧
        ¬MatchingProtected (2*h) P (2*a.toNat)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  obtain ⟨had,hsa⟩ := matching_even_indices_safe h P sw hh hs
  exact matching_safe_even_chromaticIndex h P sw hh hm had hsa

#print axioms not_protected_iff
#print axioms matching_safe_even_closed
#print axioms matching_safe_even_chromaticIndex
#print axioms matching_even_indices_safe
#print axioms matching_safe_even_from_indices
end CompositeMatchingSafeEven
