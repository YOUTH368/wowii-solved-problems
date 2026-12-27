/- SPDX-License-Identifier: MIT -/
import CompositeSafeSquareSwaps

namespace CompositeSafeSwapCount
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG Finset
open CompositeDefaultEvenKey CompositeSignedEvenKey CompositePrimeSquareEPG CompositeSafeSquareSwaps

/-- In the first block, the two switched lengths at index a are 2a−1
and 2a. Protect both the nonunit and small quotient lengths explicitly. -/
def SafeFirstBlock (h p a : ℕ) : Prop :=
  h<a ∧ a≤2*h ∧ 4*h+1≤3*a ∧ ¬ p∣(2*a-1) ∧ ¬ p∣(2*a) ∧ p<2*a-1

theorem firstBlock_is_safe (h p : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hs : ∀ a : ℤ, sw a=true → 0≤a ∧ SafeFirstBlock h p a.toNat) :
    admissible h sw ∧ SafeSquareSwaps h p sw := by
  constructor
  · intro a ha
    obtain ⟨ha0,ha1,ha2,ha3,_,_,_⟩ := hs a ha
    left
    omega
  · intro i hi b
    let a := (pairIndex h i.val).toNat
    have hai : (a:ℤ)=pairIndex h i.val := by
      dsimp [a]
      have h0 := (hs _ hi).1
      omega
    obtain ⟨_,ha1,_,_,hdOdd,hdEven,hLarge⟩ := hs (pairIndex h i.val) hi
    change h<a at ha1
    change ¬p∣2*a-1 at hdOdd
    change ¬p∣2*a at hdEven
    change p<2*a-1 at hLarge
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
    · rw [hOddN]
      exact ⟨hdOdd,hLarge⟩
    · rw [hEvenN]
      exact ⟨hdEven,by omega⟩

def subsetSwitch (T : Finset ℕ) (a : ℤ) : Bool := decide (0≤a ∧ a.toNat∈T)

def safeLayer (h : ℕ) (T : Finset ℕ) : Finset (ZMod (4*(2*h)+1)) :=
  slotLengthSet (signedEvenDiff h (subsetSwitch T) false)

def safeFamily (h : ℕ) (U : Finset ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
  U.powerset.image (safeLayer h)

theorem subsetSwitch_safe (h p : ℕ) (U T : Finset ℕ) (hT : T⊆U)
    (hU : ∀ a∈U, SafeFirstBlock h p a) :
    ∀ a : ℤ, subsetSwitch T a=true → 0≤a ∧ SafeFirstBlock h p a.toNat := by
  intro a ha
  have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
  exact ⟨ht.1,hU _ (hT ht.2)⟩

theorem safeLayer_chromaticIndex (h p : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (U T : Finset ℕ) (hT : T⊆U) (hU : ∀ a∈U, SafeFirstBlock h p a) :
    HasChromaticIndex (extendedPetersen (safeLayer h T)) (2*(2*h)+1) := by
  classical
  obtain ⟨ha,hs⟩ := firstBlock_is_safe h p (subsetSwitch T) hh
    (subsetSwitch_safe h p U T hT hU)
  exact safe_square_signed_chromaticIndex h p (subsetSwitch T) hh hn hp hp3 ha hs

theorem safeLayer_injOn_powerset (h : ℕ) (U : Finset ℕ) (hh : 1≤h)
    (hU : ∀ a∈U, 1≤a ∧ a≤2*h) :
    Set.InjOn (safeLayer h) (U.powerset : Set (Finset ℕ)) := by
  intro S hS T hT he
  have hSu := mem_powerset.mp hS
  have hTu := mem_powerset.mp hT
  ext a
  by_cases hau : a∈U
  · obtain ⟨ha0,ha1⟩ := hU a hau
    have hb := signed_layer_recovers_bit h (subsetSwitch S) (subsetSwitch T) hh he
      (a:ℤ) (by exact_mod_cast ha0) (by exact_mod_cast ha1)
    simp [subsetSwitch] at hb
    exact hb
  · have hns : a∉S := fun h => hau (hSu h)
    have hnt : a∉T := fun h => hau (hTu h)
    simp [hns,hnt]

/-- Exactly 2^|U| different literal connection sets, not claimed pairwise
nonisomorphic as unlabelled graphs. -/
theorem safeFamily_card (h : ℕ) (U : Finset ℕ) (hh : 1≤h)
    (hU : ∀ a∈U, 1≤a ∧ a≤2*h) :
    (safeFamily h U).card=2^U.card := by
  rw [safeFamily,card_image_of_injOn (safeLayer_injOn_powerset h U hh hU),card_powerset]

theorem safeFamily_chromaticIndex (h p : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (U : Finset ℕ) (hU : ∀ a∈U, SafeFirstBlock h p a) :
    ∀ R∈safeFamily h U, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  exact safeLayer_chromaticIndex h p hh hn hp hp3 U T (mem_powerset.mp hT) hU

#print axioms firstBlock_is_safe
#print axioms subsetSwitch_safe
#print axioms safeLayer_chromaticIndex
#print axioms safeLayer_injOn_powerset
#print axioms safeFamily_card
#print axioms safeFamily_chromaticIndex
end CompositeSafeSwapCount
