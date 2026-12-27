/- SPDX-License-Identifier: MIT -/
import CompositeSignedEvenKey
import CompositeIsolatedRankLayers
import CompositeSafeSwapCount

namespace CompositeSignedLayerImages
open Finset EPGHole EPGGraph EvenEPG OddEPG CompositeSignedEvenKey CompositeIsolatedRankLayers

def rankSwitch (T : Finset ℕ) (a : ℤ) : Bool := decide (a.toNat∈T)

theorem rankSwitch_eq_subsetSwitch (T : Finset ℕ) (h0 : 0∉T) :
    rankSwitch T = CompositeSafeSwapCount.subsetSwitch T := by
  funext a
  by_cases ha : 0 ≤ a
  · simp [rankSwitch,CompositeSafeSwapCount.subsetSwitch,ha]
  · have he : a.toNat=0 := by omega
    simp [rankSwitch,CompositeSafeSwapCount.subsetSwitch,ha,he,h0]

theorem switchedLength_int (T : Finset ℕ) (b : Bool) (a : ℤ) (ha : 1 ≤ a) :
    (switchedLength T b a.toNat : ℤ)=lrLength (rankSwitch T) b a := by
  have he : ((a.toNat:ℕ):ℤ)=a := by omega
  unfold switchedLength rankSwitch lrLength leftLength rightLength
  cases b <;> by_cases hs : a.toNat∈T <;> simp [hs] <;> omega

theorem even_switch_agreement (h : ℕ) (T : Finset ℕ) (hT : ∀ i∈T,h < i)
    (j : ℤ) (hj : 0 ≤ j) (hju : j < 2*(h:ℤ)) :
    rankSwitch T (pairIndex h j)=rankSwitch T (evenIndex h j) := by
  by_cases hc : j < (h:ℤ)
  · simp [evenIndex,hc]
  · have hp : pairIndex h j ≤ (h:ℤ) := by unfold pairIndex; rw [if_neg hc]; omega
    have he : evenIndex h j ≤ (h:ℤ) := by
      unfold evenIndex
      rw [if_neg hc]
      split <;> omega
    have hn1 : (pairIndex h j).toNat∉T := fun hm=>by have := hT _ hm; omega
    have hn2 : (evenIndex h j).toNat∉T := fun hm=>by have := hT _ hm; omega
    simp [rankSwitch,hn1,hn2]

theorem even_slot_switched (h : ℕ) (T : Finset ℕ) (hh : 1 ≤ h)
    (hT : ∀ i∈T,h < i) (b : Bool) (i : Fin (2*h)) :
    ∃ a∈Icc 1 (2*h), (signedEvenDiff h (rankSwitch T) b i).val=switchedLength T b a := by
  let j : ℤ := i.val
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hju : j < 2*(h:ℤ) := by dsimp [j]; exact_mod_cast i.isLt
  have hh' : 1 ≤ (h:ℤ) := by exact_mod_cast hh
  have hkey := signedEvenDiff_val h (rankSwitch T) hh b i
  change ((signedEvenDiff h (rankSwitch T) b i).val:ℤ)=slotInt (h:ℤ) (rankSwitch T) b j at hkey
  have hs := even_switch_agreement h T hT j hj hju
  by_cases heq : b=rankSwitch T (pairIndex h j)
  · let a := pairIndex h j
    have ha := pairIndex_bounds hh' hj hju
    refine ⟨a.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    have he := switchedLength_int T b a ha.1
    change (_:ℤ)=slotInt (h:ℤ) (rankSwitch T) b j at hkey
    rw [slotInt,if_pos heq,oddLen] at hkey
    have ht : lrLength (rankSwitch T) b a=2*a-1 := by
      change b=rankSwitch T a at heq
      unfold lrLength leftLength rightLength
      cases b <;> simp_all
    rw [ht] at he
    omega
  · let a := evenIndex h j
    have ha := evenIndex_bounds hh' hj hju
    refine ⟨a.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    have he := switchedLength_int T b a ha.1
    rw [slotInt,if_neg heq,evenLen] at hkey
    rw [hs] at heq
    change b ≠ rankSwitch T a at heq
    have ht : lrLength (rankSwitch T) b a=2*a := by
      unfold lrLength leftLength rightLength
      cases b <;> simp_all
    rw [ht] at he
    omega

theorem even_layer_image (h : ℕ) (T : Finset ℕ) (hh : 1 ≤ h)
    (hT : ∀ i∈T,h < i) (b : Bool) :
    ((univ : Finset (Fin (2*h))).image (fun i=>(signedEvenDiff h (rankSwitch T) b i).val))=
      (Icc 1 (2*h)).image (switchedLength T b) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := even_slot_switched h T hh hT b i
    exact mem_image.mpr ⟨j,hj,he.symm⟩
  · rw [card_image_of_injOn]
    swap
    · intro a ha c hc he
      exact switched_inj T b (show 1 ≤ a from (mem_Icc.mp ha).1) (show 1 ≤ c from (mem_Icc.mp hc).1) he
    rw [card_image_of_injective]
    swap
    · intro i j he
      have hv := ZMod.val_injective _ he
      have hEq := signedEvenDiff_injective h (rankSwitch T) hh (a₁:=(b,i)) (a₂:=(b,j))
        (show signedEvenDiff h (rankSwitch T) b i=signedEvenDiff h (rankSwitch T) b j from hv)
      exact congrArg Prod.snd hEq
    simp [Nat.card_Icc]

theorem odd_slot_switched (k : ℕ) (T : Finset ℕ) (order : ℤ→ℤ)
    (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (b : Bool) (i : Fin k) :
    (order (slot i)).toNat∈Icc 1 k ∧
      (slotDiff k order (rankSwitch T) b i).val=switchedLength T b (order (slot i)).toNat := by
  let a := order (slot i)
  have ha := ord.mapsTo (slot_mem i)
  change a∈Set.Icc 1 (k:ℤ) at ha
  obtain ⟨ha1,ha2⟩ := ha
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  obtain ⟨hb1,hb2⟩ := lrLength_bounds (rankSwitch T) b (show a∈Set.Icc 1 (k:ℤ) from ⟨ha1,ha2⟩)
  have hv : ((slotDiff k order (rankSwitch T) b i).val:ℤ)=lrLength (rankSwitch T) b a := by
    unfold slotDiff
    change (((lrLength (rankSwitch T) b a : ZMod (4*k+1))).val:ℤ)=_
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
    push_cast
    omega
  have he := switchedLength_int T b a ha1
  change (slotDiff k order (rankSwitch T) b i).val=switchedLength T b a.toNat
  exact_mod_cast hv.trans he.symm

theorem odd_layer_image (k : ℕ) (T : Finset ℕ) (order : ℤ→ℤ)
    (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ))) (b : Bool) :
    ((univ : Finset (Fin k)).image (fun i=>(slotDiff k order (rankSwitch T) b i).val))=
      (Icc 1 k).image (switchedLength T b) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,he⟩ := odd_slot_switched k T order ord b i
    exact mem_image.mpr ⟨_,hi,he.symm⟩
  · intro ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hj' : (j:ℤ)∈Set.Icc 1 (k:ℤ) := ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    obtain ⟨r,hr,he⟩ := ord.surjOn hj'
    obtain ⟨i,hi⟩ := slot_surj hr
    obtain ⟨_,heq⟩ := odd_slot_switched k T order ord b i
    rw [hi,he,Int.toNat_natCast] at heq
    exact mem_image.mpr ⟨i,mem_univ _,heq⟩

#print axioms rankSwitch_eq_subsetSwitch
#print axioms switchedLength_int
#print axioms even_switch_agreement
#print axioms even_slot_switched
#print axioms even_layer_image
#print axioms odd_slot_switched
#print axioms odd_layer_image
end CompositeSignedLayerImages
