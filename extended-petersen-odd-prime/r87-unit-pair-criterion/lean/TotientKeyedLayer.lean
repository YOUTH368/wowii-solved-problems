/- SPDX-License-Identifier: MIT -/
import TotientGrouping
import CompositeOneUnitKeyed
import CompositeKeyedLayer

namespace TotientKeyedLayer
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer CompositeUnitNormalize CompositeOneUnitKeyed
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem keyed_pair_one_unit {k a b : ℕ} (hk : 0<k) (hu : OneUnitAt k) (key : ℕ → V k)
    (ha : a ∈ Icc 1 (2*k)) (hb : b ∈ Icc 1 (2*k)) (hab : a≠b)
    (hg : (4*k+1).Coprime b) : KeyedLayer k {a,b} key := by
  have ha' : (a:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={a}) (singleton_subset_iff.mpr ha) (mem_image.mpr ⟨a,mem_singleton_self _,rfl⟩)
  have hb' : (b:V k) ∈ positiveLengths (4*k+1) :=
    lengths_subset (X:={b}) (singleton_subset_iff.mpr hb) (mem_image.mpr ⟨b,mem_singleton_self _,rfl⟩)
  have hab' : (a:V k)≠b := fun h => hab (cast_injOn (k:=k) ha hb h)
  obtain ⟨cₐ,cᵦ,hca,hcb,hdis,hcov,hka,hkb⟩ := pair_cycles_keyed_one_unit k hk hu
    (a:V k) (b:V k) (key a) (key b) ha' hb' hab'
    (Or.inr ((ZMod.isUnit_iff_coprime b (4*k+1)).mpr hg.symm))
  let c := fun z => if z=a then cₐ else cᵦ
  refine ⟨c,?_,?_,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa only [c,if_pos rfl] using hca
    · simpa [c,hab.symm] using hcb
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · simpa [c] using hka
    · simpa [c,hab.symm] using hkb
  · intro z hz w hw hne
    simp only [mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hne rfl).elim
    · simpa [c,hab.symm] using hdis
    · simpa [c,hab.symm] using hdis.symm
    · exact (hne rfl).elim
  · intro e
    change e∈edgeCover (lengths k {a,b}) ↔ _
    rw [show lengths k {a,b}={(a:V k),(b:V k)} by simp [lengths],← hcov]
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (h|h)
      · exact ⟨a,Or.inl rfl,by simpa [c] using h⟩
      · exact ⟨b,Or.inr rfl,by simpa [c,hab.symm] using h⟩
    · rintro ⟨z,(rfl|rfl),hz⟩
      · exact Or.inl (by simpa [c] using hz)
      · exact Or.inr (by simpa [c,hab.symm] using hz)

theorem keyed_layer_totient (k : ℕ) (hk : 0<k) (X : Finset ℕ)
    (hX : X⊆Icc 1 (2*k)) (hcard : X.card=k)
    (ht : 3*k+k%2≤(4*k+1).totient) (hu : OneUnitAt k)
    (key : ℕ → V k) : KeyedLayer k X key := by
  classical
  obtain ⟨R,A,B,hRX,_,hUnits,hAB,hdis,e,he⟩ :=
    OneUnitGrouping.totient_grouping k hk ht X hX hcard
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

#print axioms keyed_pair_one_unit
#print axioms keyed_layer_totient
end TotientKeyedLayer
