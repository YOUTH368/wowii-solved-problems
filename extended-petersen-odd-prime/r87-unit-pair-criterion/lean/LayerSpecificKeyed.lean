/- SPDX-License-Identifier: MIT -/
import TotientKeyedLayer
namespace LayerSpecificKeyed
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer CompositeUnitNormalize TotientKeyedLayer
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem keyed_layer_count (k : ℕ) (hk : 0<k) (X : Finset ℕ)
    (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k)
    (ht : (X.filter (fun a => ¬ (4*k+1).Coprime a)).card ≤ k/2) (hu : OneUnitAt k)
    (key : ℕ → V k) : KeyedLayer k X key := by
  classical
  obtain ⟨R,A,B,hRX,_,hUnits,hAB,hdis,e,he⟩ :=
    OneUnitGrouping.unit_grouping_of_count (4*k+1) X k hcard ht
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
    exact keyed_pair_one_unit hk hu key (hX (hAx a.property)) (hX (hBx (e a).property))
      (fun hh => disjoint_left.mp hdis a.property (hh ▸ (e a).property)) (he (e a).val (e a).property)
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
  have hUnion := keyed_union key (hRX.trans hX) (union_subset (hAx.trans hX) (hBx.trans hX))
    hRAB hRPart hPart
  have hfull : R∪(A∪B)=X := by rw [hAB,union_comm,sdiff_union_of_subset hRX]
  rwa [hfull] at hUnion

#print axioms keyed_layer_count
end LayerSpecificKeyed
