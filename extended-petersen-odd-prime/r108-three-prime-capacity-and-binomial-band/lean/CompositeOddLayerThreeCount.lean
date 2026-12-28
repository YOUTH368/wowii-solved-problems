/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairPrimeThree
import CompositeWideAllowedRanks

namespace CompositeOddLayerThreeCount
open Finset CompositeVariablePairGraph CompositeVariablePairCapacity CompositeVariablePairPrimeThree
open CompositeIsolatedRankLayers CompositeWideAllowedRanks

def gainRanks (U : Finset ℕ) : Finset ℕ := U.filter (fun i=>i%3=0)
def lossRanks (U : Finset ℕ) : Finset ℕ := U.filter (fun i=>i%3=2)
def neutralRanks (U : Finset ℕ) : Finset ℕ := U.filter (fun i=>i%3=1)
def baseRanks (k : ℕ) : Finset ℕ := (Icc 1 k).filter (fun i=>i%3=2)

theorem rank_classes_cover (U : Finset ℕ) :
    gainRanks U∪lossRanks U∪neutralRanks U=U := by
  ext i
  simp only [gainRanks,lossRanks,neutralRanks,mem_union,mem_filter]
  constructor
  · tauto
  · intro h
    have hm : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
    tauto

theorem rank_classes_disjoint (U : Finset ℕ) :
    Disjoint (gainRanks U) (lossRanks U) ∧
    Disjoint (gainRanks U) (neutralRanks U) ∧
    Disjoint (lossRanks U) (neutralRanks U) := by
  simp only [gainRanks,lossRanks,neutralRanks,disjoint_left,mem_filter]
  constructor
  · intro i h1 h2
    omega
  · constructor <;> intro i h1 h2 <;> omega

theorem baseRanks_card (k : ℕ) : (baseRanks k).card=(k+1)/3 := by
  have he : baseRanks k=(range ((k+1)/3)).image (fun j=>3*j+2) := by
    ext i
    simp only [baseRanks,mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i/3,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,card_image_of_injective,card_range]
  intro i j h
  change 3*i+2=3*j+2 at h
  omega

theorem oddLayerSet_subset (k : ℕ) (T : Finset ℕ) (b : Bool) :
    oddLayerSet k T b ⊆ Icc 1 (2*k) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact switched_mem k T b i hi

theorem oddLayerSet_card (k : ℕ) (T : Finset ℕ) (b : Bool) :
    (oddLayerSet k T b).card=k := by
  unfold oddLayerSet
  rw [card_image_of_injOn,Nat.card_Icc]
  · omega
  · intro i hi j hj he
    have hi1 : i ∈ Set.Ici 1 := (mem_Icc.mp hi).1
    have hj1 : j ∈ Set.Ici 1 := (mem_Icc.mp hj).1
    exact switched_inj T b hi1 hj1 he

theorem oddLayers_disjoint (k : ℕ) (T : Finset ℕ) :
    Disjoint (oddLayerSet k T false) (oddLayerSet k T true) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  obtain ⟨j,hj,hf⟩ := mem_image.mp hb
  have hi' := mem_Icc.mp hi; have hj' := mem_Icc.mp hj
  have hI := switched_bounds T false i
  have hJ := switched_bounds T true j
  have heq : i=j := by omega
  subst j
  by_cases ht : i∈T <;> simp [switchedLength,ht] at he hf <;> omega

theorem oddLayers_cover (k : ℕ) (T : Finset ℕ) :
    oddLayerSet k T false ∪ oddLayerSet k T true=Icc 1 (2*k) := by
  apply subset_antisymm
  · exact union_subset (oddLayerSet_subset k T false) (oddLayerSet_subset k T true)
  · intro a ha
    have ha' := mem_Icc.mp ha
    let i := (a+1)/2
    have hi : i∈Icc 1 k := mem_Icc.mpr (by dsimp [i]; omega)
    by_cases ht : i∈T <;> by_cases ha2 : a%2=0
    · apply mem_union_left
      exact mem_image.mpr ⟨i,hi,by simp [switchedLength,ht];dsimp [i];omega⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨i,hi,by simp [switchedLength,ht];dsimp [i];omega⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨i,hi,by simp [switchedLength,ht];dsimp [i];omega⟩
    · apply mem_union_left
      exact mem_image.mpr ⟨i,hi,by simp [switchedLength,ht];dsimp [i];omega⟩

def threeCount (X : Finset ℕ) : ℕ := (X.filter (fun a=>3∣a)).card

theorem oddLayers_total_three (k : ℕ) (T : Finset ℕ) :
    threeCount (oddLayerSet k T false)+threeCount (oddLayerSet k T true)=(2*k)/3 := by
  have hd : Disjoint ((oddLayerSet k T false).filter (fun a=>3∣a))
      ((oddLayerSet k T true).filter (fun a=>3∣a)) :=
    (oddLayers_disjoint k T).mono (filter_subset _ _) (filter_subset _ _)
  unfold threeCount
  rw [←card_union_of_disjoint hd,←filter_union,oddLayers_cover]
  have he : Icc 1 (2*k)=Ioc 0 (2*k) := by ext a; simp [Nat.one_le_iff_ne_zero]
  rw [he,Nat.Ioc_filter_dvd_card_eq_div]

def activeRanks (U T : Finset ℕ) : Finset ℕ :=
  (gainRanks U∩T)∪(lossRanks U\T)

theorem firstLayer_three_count (k : ℕ) (U T : Finset ℕ)
    (hU : U⊆Icc 1 k) (hT : T⊆U) :
    threeCount (oddLayerSet k T false) =
      (k+1)/3-(lossRanks U).card+(activeRanks U T).card := by
  have hB : lossRanks U⊆baseRanks k := by
    intro i hi
    have ht := mem_filter.mp hi
    exact mem_filter.mpr ⟨hU ht.1,ht.2⟩
  let D := baseRanks k\lossRanks U
  let Y := activeRanks U T
  have hD : D⊆Icc 1 k := sdiff_subset.trans (filter_subset _ _)
  have hY : Y⊆Icc 1 k := by
    unfold Y activeRanks
    exact union_subset ((inter_subset_left.trans (filter_subset _ _)).trans hU)
      ((sdiff_subset.trans (filter_subset _ _)).trans hU)
  have hd : Disjoint D Y := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hi
    have hm := (mem_filter.mp hb).2
    rcases mem_union.mp hj with ha|ha
    · have ha' := (mem_filter.mp (mem_inter.mp ha).1).2
      omega
    · exact hn (mem_sdiff.mp ha).1
  have he : (oddLayerSet k T false).filter (fun a=>3∣a) =
      (D∪Y).image (switchedLength T false) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha',hdiv⟩ := mem_filter.mp ha
      obtain ⟨i,hi,heq⟩ := mem_image.mp ha'
      rw [←heq] at hdiv
      have h0 := (mem_Icc.mp hi).1
      apply mem_image.mpr
      refine ⟨i,?_,heq⟩
      by_cases ht : i∈T
      · simp [switchedLength,ht] at hdiv
        have hA : i∈gainRanks U := mem_filter.mpr ⟨hT ht,by omega⟩
        exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hA,ht⟩))
      · simp [switchedLength,ht] at hdiv
        have hb : i∈baseRanks k := mem_filter.mpr ⟨hi,by omega⟩
        by_cases hB' : i∈lossRanks U
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hB',ht⟩))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,hB'⟩)
    · rintro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have hi' := (union_subset hD hY) hi
      have h0 := (mem_Icc.mp hi').1
      refine mem_filter.mpr ⟨mem_image.mpr ⟨i,hi',rfl⟩,?_⟩
      rcases mem_union.mp hi with hD'|hY'
      · obtain ⟨hb,hn⟩ := mem_sdiff.mp hD'
        have hm := (mem_filter.mp hb).2
        have hnt : i∉T := fun ht=>hn (mem_filter.mpr ⟨hT ht,hm⟩)
        simp [switchedLength,hnt]
        omega
      · rcases mem_union.mp hY' with hA|hB'
        · obtain ⟨ha,ht⟩ := mem_inter.mp hA
          have hm := (mem_filter.mp ha).2
          simp [switchedLength,ht]
          omega
        · obtain ⟨hb,hn⟩ := mem_sdiff.mp hB'
          have hm := (mem_filter.mp hb).2
          simp [switchedLength,hn]
          omega
  unfold threeCount
  rw [he,card_image_of_injOn,card_union_of_disjoint hd]
  · unfold D Y
    rw [card_sdiff_of_subset hB,baseRanks_card]
  · intro i hi j hj h
    have hi1 : i∈Set.Ici 1 := (mem_Icc.mp ((union_subset hD hY) hi)).1
    have hj1 : j∈Set.Ici 1 := (mem_Icc.mp ((union_subset hD hY) hj)).1
    exact switched_inj T false hi1 hj1 h

def capacityBand (k b s : ℕ) : Prop :=
  (2*k)/3-k/2≤(k+1)/3-b+s ∧ (k+1)/3-b+s≤k/2
instance (k b s : ℕ) : Decidable (capacityBand k b s) := by unfold capacityBand; infer_instance

theorem odd_capacity_iff_band (k : ℕ) (U T : Finset ℕ) (hU : U⊆Icc 1 k) (hT : T⊆U)
    (h3 : 3∣4*k+1) :
    (∀ b,PrimeCapacity (4*k+1) (oddLayerSet k T b)) ↔
      capacityBand k (lossRanks U).card (activeRanks U T).card := by
  have h1 := firstLayer_three_count k U T hU hT
  have h2 := oddLayers_total_three k T
  constructor
  · intro h
    have hl := (prime_capacity_iff_three k _ (oddLayerSet_subset k T false) (oddLayerSet_card k T false)).mp (h false) h3
    have hr := (prime_capacity_iff_three k _ (oddLayerSet_subset k T true) (oddLayerSet_card k T true)).mp (h true) h3
    change threeCount (oddLayerSet k T false)≤k/2 at hl
    change threeCount (oddLayerSet k T true)≤k/2 at hr
    unfold capacityBand
    omega
  · intro h b
    unfold capacityBand at h
    apply (prime_capacity_iff_three k _ (oddLayerSet_subset k T b) (oddLayerSet_card k T b)).mpr
    intro _
    change threeCount (oddLayerSet k T b)≤k/2
    cases b <;> omega

#print axioms rank_classes_cover
#print axioms rank_classes_disjoint
#print axioms baseRanks_card
#print axioms oddLayerSet_subset
#print axioms oddLayerSet_card
#print axioms oddLayers_disjoint
#print axioms oddLayers_cover
#print axioms oddLayers_total_three
#print axioms firstLayer_three_count
#print axioms odd_capacity_iff_band
end CompositeOddLayerThreeCount
