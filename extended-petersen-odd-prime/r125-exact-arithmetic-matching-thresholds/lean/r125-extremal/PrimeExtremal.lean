/- SPDX-License-Identifier: MIT -/
import PrimeIsoTransport
import PrimeWeight
import SupportExtremal
import TypeGraph
namespace PrimeExtremal
open Finset BooleanMeasure PrimeIndex SupportFamily
variable (P : Finset ℕ)

def primePrefix (j : ℕ) : Finset ℕ := decode P (initialSegment P.card j)
def candidate (j : ℕ) : ℕ := FoldedHostCounts.coeff P (TypeGraph.meet P (primePrefix P j))

theorem prefix_subset (j:ℕ) : primePrefix P j⊆P := decode_subset P _
theorem prefix_nonempty_nat {j:ℕ} (hj:0<j) (hjn:j≤P.card) : (primePrefix P j).Nonempty := by
  obtain ⟨i,hi⟩:=SupportFamily.prefix_nonempty hj hjn
  exact ⟨idx P i,mem_map.mpr ⟨i,hi,rfl⟩⟩

theorem disj_iff_not_disjoint (S A:Cube P.card) : A∈disj S ↔ ¬ Disjoint A S := by
  rw [disj_mem,disjoint_left]
  push Not
  constructor
  · rintro ⟨i,hi,ha⟩
    exact ⟨i,ha,hi⟩
  · rintro ⟨i,ha,hi⟩
    exact ⟨i,hi,ha⟩

theorem encode_meet (S:Cube P.card) :
    familyEncode P (TypeGraph.meet P (decode P S)) = disj S := by
  ext A
  simp only [familyEncode,mem_image,TypeGraph.mem_meet]
  rw [disj_iff_not_disjoint]
  constructor
  · rintro ⟨B,⟨hB,hd⟩,rfl⟩ h
    apply hd
    rw [←disjoint_encode P hB (decode_subset P S),encode_decode]
    exact h
  · intro h
    refine ⟨decode P A,⟨decode_subset P A,?_⟩,encode_decode P A⟩
    intro hd
    apply h
    have hh:Disjoint (encode P (decode P A)) (encode P (decode P S)) :=
      (disjoint_encode P (decode_subset P A) (decode_subset P S)).mpr hd
    simpa only [encode_decode] using hh

theorem family_encode_inj {T U:Finset (Finset ℕ)}
    (hT:∀A∈T,A⊆P) (hU:∀A∈U,A⊆P) (he:familyEncode P T=familyEncode P U) : T=U := by
  ext A
  constructor <;> intro ha
  · have h:encode P A∈familyEncode P U:=he ▸ mem_image_of_mem _ ha
    obtain ⟨B,hB,hBA⟩:=mem_image.mp h
    exact (encode_inj P (hU B hB) (hT A ha) hBA) ▸ hB
  · have h:encode P A∈familyEncode P T:=he.symm ▸ mem_image_of_mem _ ha
    obtain ⟨B,hB,hBA⟩:=mem_image.mp h
    exact (encode_inj P (hT B hB) (hU A ha) hBA) ▸ hB

theorem normalized_coeff (hp:∀p∈P,3≤p) (T:Finset (Finset ℕ)) (hT:∀A∈T,A⊆P) :
    (PrimeSupportCounts.prodP P:ℚ)*objective (bias P) (familyEncode P T) =
      (FoldedHostCounts.coeff P T:ℚ) := by
  rw [objective,mul_add,←family_encode_iso P T hT,normalized_family P hp T hT,
    normalized_family P hp (FoldedHostCounts.iso T) (fun A ha=>hT A (mem_filter.mp ha).1)]
  simp [FoldedHostCounts.coeff]

theorem candidate_normalized (hp:∀p∈P,3≤p) {j:ℕ} (hj:0<j) (hjn:j≤P.card) :
    (candidate P j:ℚ) = (PrimeSupportCounts.prodP P:ℚ)*
      (1-andGap (bias P) (complementBias (bias P)) (initialSegment P.card j)) := by
  unfold candidate primePrefix
  rw [←normalized_coeff P hp _ (fun A ha=>(TypeGraph.mem_meet.mp ha).1),encode_meet,
    obj_disj _ (SupportFamily.prefix_nonempty hj hjn)]

theorem coeff_reduce (hp:∀p∈P,3≤p) (hP:P.Nonempty) (T:Finset (Finset ℕ))
    (hT:∀A∈T,A⊆P ∧ A.Nonempty) :
    ∃ j:ℕ, 0<j ∧ j≤P.card ∧ FoldedHostCounts.coeff P T≤candidate P j ∧
      (FoldedHostCounts.coeff P T=candidate P j → T=TypeGraph.meet P (primePrefix P j)) := by
  have hM : (0:ℚ) < PrimeSupportCounts.prodP P := by
    exact_mod_cast (Finset.prod_pos (fun p hp'=> (lt_of_lt_of_le (by decide : 0 < 3) (hp p hp'))) : 0 < PrimeSupportCounts.prodP P)
  obtain ⟨j,hj,hjn,hbound,heq⟩:=reduce_objective (bias P) (bias_bound P hp) (bias_anti P hp)
    (card_pos.mpr hP) (familyEncode P T) (by
      intro A ha
      obtain ⟨B,hB,rfl⟩:=mem_image.mp ha
      exact encode_nonempty P (hT B hB).1 (hT B hB).2)
  have hc:=candidate_normalized P hp hj hjn
  have ht:=normalized_coeff P hp T (fun A ha=>(hT A ha).1)
  refine ⟨j,hj,hjn,?_,?_⟩
  · exact_mod_cast (show (FoldedHostCounts.coeff P T:ℚ) ≤ candidate P j from by
      rw [←ht,hc];exact mul_le_mul_of_nonneg_left hbound hM.le)
  · intro h
    apply family_encode_inj P (fun A ha=>(hT A ha).1) (fun A ha=>(TypeGraph.mem_meet.mp ha).1)
    unfold primePrefix
    rw [encode_meet]
    apply heq
    have hh:(PrimeSupportCounts.prodP P:ℚ)*objective (bias P) (familyEncode P T)=
      (PrimeSupportCounts.prodP P:ℚ)*(1-andGap (bias P) (complementBias (bias P)) (initialSegment P.card j)) := by
      rw [ht,←hc,h]
    exact (mul_left_cancel₀ (ne_of_gt hM) hh)

def values : Finset ℕ := (Icc 1 P.card).image (candidate P)
theorem values_nonempty (hP:P.Nonempty) : (values P).Nonempty :=
  ⟨candidate P 1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_refl _,card_pos.mpr hP⟩,rfl⟩⟩
def Lambda (hP:P.Nonempty) : ℕ := (values P).max' (values_nonempty P hP)

theorem coeff_max (hp:∀p∈P,3≤p) (hP:P.Nonempty) (T:Finset (Finset ℕ))
    (hT:∀A∈T,A⊆P ∧ A.Nonempty) :
    FoldedHostCounts.coeff P T≤Lambda P hP ∧
      (FoldedHostCounts.coeff P T=Lambda P hP →
        ∃ j:ℕ,0<j ∧ j≤P.card ∧ T=TypeGraph.meet P (primePrefix P j)) := by
  obtain ⟨j,hj,hjn,hb,he⟩:=coeff_reduce P hp hP T hT
  have hc : candidate P j≤Lambda P hP:=le_max' _ _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,hjn⟩,rfl⟩)
  exact ⟨hb.trans hc,fun h=>⟨j,hj,hjn,he (le_antisymm hb (h ▸ hc))⟩⟩

theorem coeff_attained (hP:P.Nonempty) :
    ∃ j:ℕ,0<j ∧ j≤P.card ∧ candidate P j=Lambda P hP := by
  obtain ⟨j,hj,he⟩:=mem_image.mp (max'_mem _ (values_nonempty P hP))
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,he⟩

#print axioms prefix_subset
#print axioms prefix_nonempty_nat
#print axioms encode_meet
#print axioms family_encode_inj
#print axioms normalized_coeff
#print axioms candidate_normalized
#print axioms coeff_reduce
#print axioms coeff_max
#print axioms coeff_attained
end PrimeExtremal
