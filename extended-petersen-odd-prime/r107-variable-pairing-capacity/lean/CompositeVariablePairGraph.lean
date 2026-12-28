/- SPDX-License-Identifier: MIT -/
import CompositeVariablePairCapacity
import CompositeBroadSignedFamily

namespace CompositeVariablePairGraph
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeKeyedLayer CompositePairCycles CompositeAbstractKeyedEPG
open CompositeVariablePairCapacity CompositeSignedEvenKey CompositeBroadSignedFamily
open CompositeSignedLayerImages CompositeSafeSwapCount CompositeOddPowerSwapCount CompositeIsolatedRankLayers
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem keyed_layer_of_grouping (k : ℕ) (hk : 0<k) (X : Finset ℕ)
    (hX : X⊆Icc 1 (2*k)) (hG : CoprimeGrouping (4*k+1) X)
    (key : ℕ→V k) : KeyedLayer k X key := by
  classical
  obtain ⟨R,A,B,hRX,_,hUnits,hAB,hdis,e,he⟩ :=
    hG
  have hAx : A⊆X := by
    intro a ha
    have hm := mem_union_left B ha
    rw [hAB] at hm
    exact (mem_sdiff.mp hm).1
  have hBx : B⊆X := by
    intro a ha
    have hm := mem_union_right A ha
    rw [hAB] at hm
    exact (mem_sdiff.mp hm).1
  let D : A → Finset ℕ := fun a => {a.val,(e a).val}
  have hDsub : ∀ a : A, D a⊆Icc 1 (2*k) := by
    intro a z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hX (hAx a.property)
    · exact hX (hBx (e a).property)
  have hDdis : ∀ a b : A, a≠b → Disjoint (D a) (D b) := by
    intro a b hne
    apply disjoint_left.mpr
    intro z ha hb
    simp only [D,mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hne (Subtype.ext (ha.symm.trans hb))
    · exact disjoint_left.mp hdis (ha ▸ a.property) (hb ▸ (e b).property)
    · exact disjoint_left.mp hdis (hb ▸ b.property) (ha ▸ (e a).property)
    · exact hne (e.injective (Subtype.ext (ha.symm.trans hb)))
  have hloc : ∀ a : A, KeyedLayer k (D a) key := by
    intro a
    exact keyed_pair hk (CompositeOddBFMActual.bfm_actual k hk) key (hX (hAx a.property)) (hX (hBx (e a).property))
      (fun hh => disjoint_left.mp hdis a.property (hh ▸ (e a).property)) (he a)
  have hPart := keyed_biUnion (univ : Finset A) D key (fun a _=>hDsub a)
    (fun a _ b _ hne=>hDdis a b hne) (fun a _=>hloc a)
  have hDcover : (univ : Finset A).biUnion D=A∪B := by
    ext z
    simp only [mem_biUnion,mem_univ,true_and,D,mem_insert,mem_singleton,mem_union]
    constructor
    · rintro ⟨a,h|h⟩
      · exact Or.inl (h ▸ a.property)
      · exact Or.inr (h ▸ (e a).property)
    · rintro (ha|hb)
      · exact ⟨⟨z,ha⟩,Or.inl rfl⟩
      · obtain ⟨a,ha⟩ := e.surjective ⟨z,hb⟩
        exact ⟨a,Or.inr (congrArg Subtype.val ha).symm⟩
  rw [hDcover] at hPart
  have hRPart := keyed_biUnion R (fun a => {a}) key
      (fun a ha=>singleton_subset_iff.mpr (hX (hRX ha)))
      (fun a _ b _ hne=>by simp [hne])
      (fun a ha=>keyed_singleton key (hX (hRX ha)) (hUnits a ha))
  have hRcover : R.biUnion (fun a => {a})=R := by
    ext z
    simp
  rw [hRcover] at hRPart
  have hRAB : Disjoint R (A∪B) := by
    rw [hAB]
    exact disjoint_sdiff
  have hu := keyed_union key (hRX.trans hX) (union_subset (hAx.trans hX) (hBx.trans hX))
    hRAB hRPart hPart
  have hfull : R∪(A∪B)=X := by rw [hAB,union_comm,sdiff_union_of_subset hRX]
  rwa [hfull] at hu


def layerLengths (k : ℕ) (d : Bool→Fin k→V k) (b : Bool) : Finset ℕ :=
  (univ : Finset (Fin k)).image (fun i=>(d b i).val)

theorem layerLengths_subset (k : ℕ) (d : Bool→Fin k→V k)
    (hpos : ∀ b i,d b i∈positiveLengths (4*k+1)) (b : Bool) :
    layerLengths k d b⊆Icc 1 (2*k) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have hh := (mem_positiveLengths_iff _).mp (hpos b i)
  exact mem_Icc.mpr ⟨hh.1,by omega⟩

theorem layerLengths_card (k : ℕ) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2)) (b : Bool) :
    (layerLengths k d b).card=k := by
  unfold layerLengths
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j he
  exact congrArg Prod.snd (hi (a₁:=(b,i)) (a₂:=(b,j)) (ZMod.val_injective _ he))

/-- Variable pairings may be chosen independently in each cyclic layer;
the original key slot order remains unchanged. -/
theorem variable_rainbow (k : ℕ) (hk : 0<k) (d : Bool→Fin k→V k)
    (hG : ∀ b,CoprimeGrouping (4*k+1) (layerLengths k d b))
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  apply keyed_rainbow_chromaticIndex k hk d _ hi hmem honto f hf hkey
  intro b key
  exact keyed_layer_of_grouping k hk _ (layerLengths_subset k d hmem b) (hG b) key

theorem capacity_rainbow (k : ℕ) (hk : 0<k) (d : Bool→Fin k→V k)
    (hp : (4*k+1).primeFactors.card≤2)
    (hc : ∀ b,PrimeCapacity (4*k+1) (layerLengths k d b))
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈edgeOrbit (d b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (d false))) (2*k+1) :=
  variable_rainbow k hk d (fun b=>two_prime_capacity_sufficient _ (by omega) _ hp (hc b))
    hi hmem honto f hf hkey

def evenLayerSet (h : ℕ) (sw : ℤ→Bool) (b : Bool) : Finset ℕ :=
  layerLengths (2*h) (signedEvenDiff h sw) b

theorem grouped_even_actual (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw)
    (hG : ∀b,CoprimeGrouping (4*(2*h)+1) (evenLayerSet h sw b)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  exact variable_rainbow (2*h) (by omega) (signedEvenDiff h sw) hG
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (dependent_label_injective h sw hh ha) (dependent_even_key h sw hh ha)

theorem capacity_even_actual (h : ℕ) (sw : ℤ→Bool) (hh : 1≤h)
    (ha : admissibleDependent h sw) (hp : (4*(2*h)+1).primeFactors.card≤2)
    (hc : ∀ b,PrimeCapacity (4*(2*h)+1) (evenLayerSet h sw b)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) :=
  grouped_even_actual h sw hh ha (fun b=>two_prime_capacity_sufficient _ (by omega) _ hp (hc b))

def oddLayerSet (k : ℕ) (T : Finset ℕ) (b : Bool) : Finset ℕ :=
  (Icc 1 k).image (switchedLength T b)

theorem grouped_odd_order (k : ℕ) (hk : 0<k) (T : Finset ℕ)
    (h0 : 0∉T) (hG : ∀b,CoprimeGrouping (4*k+1) (oddLayerSet k T b))
    (order : ℤ→ℤ) (ord : Set.BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k)→V k) (hf : Function.Injective f)
    (hkey : ∀ b i,s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order (subsetSwitch T) b i)) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k (subsetSwitch T))) (2*k+1) := by
  let sw:=subsetSwitch T
  have he : rankSwitch T=sw := rankSwitch_eq_subsetSwitch _ h0
  have hL b := odd_layer_image k T order ord b
  rw [he] at hL
  have hg (b : Bool) : CoprimeGrouping (4*k+1) (layerLengths k (slotDiff k order sw) b) := by
    unfold layerLengths
    rw [hL b]
    exact hG b
  rw [←sideDiffs_eq_prescribed sw ord]
  exact variable_rainbow k hk (slotDiff k order sw) hg
    (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey

theorem grouped_odd_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T)
    (hG : ∀b,CoprimeGrouping (4*k+1) (oddLayerSet k T b))
    (hS : ∀ i∈T,oddAllowed k (i:ℤ)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) := by
  let sw:=subsetSwitch T
  have hs : ∀ i, sw i=true → oddAllowed k i := by
    intro i hi
    have h : 0 ≤ i ∧ i.toNat∈T := of_decide_eq_true hi
    have he : (i.toNat:ℤ)=i := by omega
    rw [←he]
    exact hS _ h.2
  change HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) _
  by_cases h3 : k%4=3
  · let r : ℤ:=3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using hs i hi
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    apply grouped_odd_order k (by omega) T h0 hG
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have hm1 : k%4=1 := by omega
    let r : ℤ:=(3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast hm1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hs i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    apply grouped_odd_order k (by omega) T h0 hG
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h


theorem capacity_odd_actual (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (T : Finset ℕ) (h0 : 0∉T) (hS : ∀ i∈T,oddAllowed k (i:ℤ))
    (hp : (4*k+1).primeFactors.card≤2)
    (hc : ∀ b,PrimeCapacity (4*k+1) (oddLayerSet k T b)) :
    HasChromaticIndex (extendedPetersen (oddSafeLayer k T)) (2*k+1) :=
  grouped_odd_actual k hk hodd T h0
    (fun b=>two_prime_capacity_sufficient _ (by omega) _ hp (hc b)) hS

#print axioms keyed_layer_of_grouping
#print axioms layerLengths_subset
#print axioms layerLengths_card
#print axioms variable_rainbow
#print axioms capacity_rainbow
#print axioms grouped_even_actual
#print axioms capacity_even_actual
#print axioms grouped_odd_order
#print axioms grouped_odd_actual
#print axioms capacity_odd_actual
end CompositeVariablePairGraph
