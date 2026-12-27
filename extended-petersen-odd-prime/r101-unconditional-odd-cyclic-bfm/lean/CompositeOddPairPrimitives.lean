import CompositePairCycles

namespace CompositeOddPairPrimitives
open Finset EPGOrbit EPGGeneral CompositePairCycles
abbrev V (k : ℕ) := ZMod (k+1)

/-- A fully actual two-orbit Hamilton decomposition, indexed by two cycles. -/
def PairDecomp (k : ℕ) (a b : V k) : Prop :=
  ∃ c₀ c₁ : V k → V k, Function.Bijective c₀ ∧ Function.Bijective c₁ ∧
    Disjoint (cyclicOrderCover c₀) (cyclicOrderCover c₁) ∧
    cyclicOrderCover c₀ ∪ cyclicOrderCover c₁ = edgeCover {a,b}

theorem pair_swap {k : ℕ} {a b : V k} : PairDecomp k a b → PairDecomp k b a := by
  rintro ⟨c,d,hc,hd,hdis,hcov⟩
  exact ⟨c,d,hc,hd,hdis,by rw [hcov,pair_comm]⟩

theorem pair_neg_left {k : ℕ} {a b : V k} : PairDecomp k (-a) b → PairDecomp k a b := by
  rintro ⟨c,d,hc,hd,hdis,hcov⟩
  refine ⟨c,d,hc,hd,hdis,?_⟩
  rw [hcov]
  ext e
  refine Sym2.ind ?_ e
  intro x y
  simp only [edgeCover_mem_iff,mem_insert,mem_singleton]
  have hsub : x-y = -(y-x) := by abel
  constructor <;> intro h <;> rcases h with (h|h)|(h|h)
  · right; left; rw [hsub,h,neg_neg]
  · left; right; exact h
  · left; left; linear_combination -h
  · right; right; exact h
  · right; left; rw [hsub,h]
  · left; right; exact h
  · left; left; linear_combination -h
  · right; right; exact h

theorem mulUnit_bijective {k : ℕ} (u : (V k)ˣ) :
    Function.Bijective (fun x : V k => x*(u:V k)) := by
  constructor
  · intro x y h
    exact u.mul_left_inj.mp h
  · intro x
    exact ⟨x*(↑u⁻¹:V k),by change x*(↑u⁻¹:V k)*(u:V k)=x; rw [mul_assoc,Units.inv_mul,mul_one]⟩

theorem mulUnit_cycle_mem {k : ℕ} (u : (V k)ˣ) (c : V k → V k) (x y : V k) :
    s(x*(u:V k),y*(u:V k)) ∈ cyclicOrderCover (fun z=>c z*(u:V k)) ↔
      s(x,y)∈cyclicOrderCover c := by
  simp only [cyclicOrderCover,mem_image,mem_univ,true_and,Sym2.eq_iff]
  constructor
  · rintro ⟨z,h|h⟩
    · exact ⟨z,Or.inl ⟨u.mul_left_inj.mp h.1,u.mul_left_inj.mp h.2⟩⟩
    · exact ⟨z,Or.inr ⟨u.mul_left_inj.mp h.1,u.mul_left_inj.mp h.2⟩⟩
  · rintro ⟨z,h|h⟩
    · exact ⟨z,Or.inl ⟨by rw [h.1],by rw [h.2]⟩⟩
    · exact ⟨z,Or.inr ⟨by rw [h.1],by rw [h.2]⟩⟩

theorem mulUnit_edge_mem {k : ℕ} (u : (V k)ˣ) (a b x y : V k) :
    s(x*(u:V k),y*(u:V k))∈edgeCover {a*(u:V k),b*(u:V k)} ↔
      s(x,y)∈edgeCover {a,b} := by
  simp only [edgeCover_mem_iff,mem_insert,mem_singleton,←sub_mul,u.mul_left_inj]

/-- Scale both actual cycle enumerations and the exact edge-set partition by
a unit in the ambient cyclic group. -/
theorem pair_mulUnit {k : ℕ} (u : (V k)ˣ) {a b : V k} (h : PairDecomp k a b) :
    PairDecomp k (a*(u:V k)) (b*(u:V k)) := by
  obtain ⟨c,d,hc,hd,hdis,hcov⟩ := h
  let c' := fun z=>c z*(u:V k)
  let d' := fun z=>d z*(u:V k)
  have hb := mulUnit_bijective u
  refine ⟨c',d',hb.comp hc,hb.comp hd,?_,?_⟩
  · apply disjoint_left.mpr
    intro e
    refine Sym2.ind ?_ e
    intro p q hp hq
    obtain ⟨x,rfl⟩ := hb.surjective p
    obtain ⟨y,rfl⟩ := hb.surjective q
    exact disjoint_left.mp hdis ((mulUnit_cycle_mem u c x y).mp hp) ((mulUnit_cycle_mem u d x y).mp hq)
  · ext e
    refine Sym2.ind ?_ e
    intro p q
    obtain ⟨x,rfl⟩ := hb.surjective p
    obtain ⟨y,rfl⟩ := hb.surjective q
    change s(x*(u:V k),y*(u:V k))∈cyclicOrderCover (fun z=>c z*(u:V k))∪
      cyclicOrderCover (fun z=>d z*(u:V k)) ↔ _
    rw [mem_union,mulUnit_cycle_mem,mulUnit_cycle_mem,←mem_union,hcov,mulUnit_edge_mem]

theorem cyclic_cover_card {k : ℕ} (hk : 2 ≤ k) (c : V k → V k)
    (hc : Function.Bijective c) : (cyclicOrderCover c).card = k+1 := by
  rw [←cyclicOrderEdges_cover]
  rw [List.toFinset_card_of_nodup (cyclicOrderEdges_nodup c hc.injective hk)]
  simp [EPGOrbit.unorderedList,cyclicOrderEdges]

theorem unit_cycle_cover {k : ℕ} (u : (V k)ˣ) :
    cyclicOrderCover (fun z : V k=>z*(u:V k))=edgeOrbit (u:V k) := by
  ext e
  simp only [cyclicOrderCover,edgeOrbit,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z*(u:V k),?_⟩
    rw [orbitEdge,add_mul,one_mul]
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (mulUnit_bijective u).surjective x
    refine ⟨z,?_⟩
    rw [orbitEdge,add_mul,one_mul]

theorem pair_two_units {k : ℕ} {a b : V k} (ha : IsUnit a) (hb : IsUnit b)
    (hne : a≠b) (hop : a≠-b) : PairDecomp k a b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨fun z=>z*(u:V k),fun z=>z*(v:V k),mulUnit_bijective u,mulUnit_bijective v,?_,?_⟩
  · rw [unit_cycle_cover,unit_cycle_cover]
    apply disjoint_left.mpr
    intro e hc' hd'
    obtain ⟨x,_,he⟩ := mem_image.mp hc'
    obtain ⟨y,_,hf⟩ := mem_image.mp hd'
    rcases (orbitEdge_eq_iff (u:V k) (v:V k) x y).mp (he.trans hf.symm) with h|h
    · exact hne h.2
    · exact hop h.2
  · rw [unit_cycle_cover,unit_cycle_cover]
    simp [edgeCover]

/-- Only a normalized nonunit a paired with 1 remains to be proved. -/
def NormalizedNonunitAt (k : ℕ) : Prop :=
  ∀ a : V k, a≠0 → ¬IsUnit a → PairDecomp k a 1

/-- The one-unit decomposition property is strictly weaker than full BFM:
only pairs containing a unit, with legitimate distinct directions. -/
def OneUnitAt (k : ℕ) : Prop :=
  ∀ a b : V k, a≠0 → b≠0 → a≠b → a≠-b →
    (IsUnit a ∨ IsUnit b) → PairDecomp k a b

/-- Actual normalization: if the second direction is a unit, send it to
1 by multiplication by its inverse; then scale the cycles back. -/
theorem one_unit_from_normalized {k : ℕ} (hN : NormalizedNonunitAt k) :
    OneUnitAt k := by
  intro a b ha hb hab hneg hu
  by_cases hau : IsUnit a
  · by_cases hbu : IsUnit b
    · exact pair_two_units hau hbu hab hneg
    · apply pair_swap
      obtain ⟨u,hu⟩ := hau
      let d := b*(↑u⁻¹:V k)
      have hda : d*(u:V k)=b := by simp [d,mul_assoc]
      have hdn : d≠0 := by intro he; rw [he,zero_mul] at hda; exact hb hda.symm
      have hdu : ¬IsUnit d := by
        intro he
        exact hbu (hda ▸ (he.mul u.isUnit))
      have h := pair_mulUnit u (hN d hdn hdu)
      rw [hda,one_mul,hu] at h
      exact h
  · obtain ⟨u,he⟩ := hu.resolve_left hau
    let d := a*(↑u⁻¹:V k)
    have hda : d*(u:V k)=a := by simp [d,mul_assoc]
    have hdn : d≠0 := by intro he'; rw [he',zero_mul] at hda; exact ha hda.symm
    have hdu : ¬IsUnit d := by
      intro h
      exact hau (hda ▸ (h.mul u.isUnit))
    have h := pair_mulUnit u (hN d hdn hdu)
    rw [hda,one_mul,he] at h
    exact h

#print axioms pair_swap
#print axioms pair_neg_left
#print axioms mulUnit_bijective
#print axioms mulUnit_cycle_mem
#print axioms mulUnit_edge_mem
#print axioms pair_mulUnit
#print axioms cyclic_cover_card
#print axioms unit_cycle_cover
#print axioms pair_two_units
#print axioms one_unit_from_normalized
end CompositeOddPairPrimitives
