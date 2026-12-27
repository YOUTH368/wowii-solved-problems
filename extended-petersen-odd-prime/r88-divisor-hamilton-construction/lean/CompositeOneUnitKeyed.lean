import CompositeUnitNormalize

namespace CompositeOneUnitKeyed
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeUnitNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Key separation uses an actual given pair decomposition. In particular
this interface does not require the external full BFMAt hypothesis. -/
theorem pair_cycles_keyed_of_decomposition (k : ℕ) (hk : 0 < k)
    (a b x y : V k)
    (ha : a ∈ positiveLengths (4*k+1)) (hb : b ∈ positiveLengths (4*k+1))
    (hab : a ≠ b) (hpair : PairDecomp k a b) :
    ∃ cₐ cᵦ : V k → V k, Function.Bijective cₐ ∧ Function.Bijective cᵦ ∧
      Disjoint (cyclicOrderCover cₐ) (cyclicOrderCover cᵦ) ∧
      cyclicOrderCover cₐ ∪ cyclicOrderCover cᵦ = edgeCover {a,b} ∧
      orbitEdge a x ∈ cyclicOrderCover cₐ ∧ orbitEdge b y ∈ cyclicOrderCover cᵦ := by
  obtain ⟨c₀,c₁,h₀,h₁,hdis,hcov⟩ := hpair
  have hnoa : a ≠ -a := fun he => positiveLengths_noOpposite a ha (he ▸ ha)
  have hnob : b ≠ -b := fun he => positiveLengths_noOpposite b hb (he ▸ hb)
  have habdis := edgeOrbit_disjoint (positiveLengths_noOpposite (n:=4*k+1)) ha hb hab
  have hcover : cyclicOrderCover c₀ ⊆ edgeOrbit a ∪ edgeOrbit b := by
    have hE : edgeCover ({a,b}:Finset (V k)) = edgeOrbit a ∪ edgeOrbit b := by
      simp [edgeCover]
    rw [← hE,← hcov]
    exact subset_union_left
  have hodd : Odd (cyclicOrderCover c₀).card := by
    rw [cyclic_cover_card hk c₀ h₀]
    exact ⟨2*k,by omega⟩
  obtain ⟨t,ht⟩ := odd_two_orbit_separating_shift (cyclicOrderCover c₀)
    a b x y hnoa hnob habdis hcover hodd
  let d₀ := fun z => c₀ z-t
  let d₁ := fun z => c₁ z-t
  obtain ⟨hd,hcov'⟩ := translated_pair_partition c₀ c₁ t a b hdis hcov
  have hka : orbitEdge a x ∈ cyclicOrderCover d₀ ↔ orbitEdge a (x+t) ∈ cyclicOrderCover c₀ :=
    translated_cycle_orbit_mem c₀ t a x
  have hkb : orbitEdge b y ∈ cyclicOrderCover d₀ ↔ orbitEdge b (y+t) ∈ cyclicOrderCover c₀ :=
    translated_cycle_orbit_mem c₀ t b y
  have hka' : orbitEdge a x ∈ cyclicOrderCover d₀ ∪ cyclicOrderCover d₁ := by
    rw [show cyclicOrderCover d₀ ∪ cyclicOrderCover d₁=edgeCover {a,b} from hcov']
    exact mem_biUnion.mpr ⟨a,by simp,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have hkb' : orbitEdge b y ∈ cyclicOrderCover d₀ ∪ cyclicOrderCover d₁ := by
    rw [show cyclicOrderCover d₀ ∪ cyclicOrderCover d₁=edgeCover {a,b} from hcov']
    exact mem_biUnion.mpr ⟨b,by simp,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩
  have hb₀ := translate_cycle_bijective h₀ t
  have hb₁ := translate_cycle_bijective h₁ t
  by_cases hx : orbitEdge a x ∈ cyclicOrderCover d₀
  · have hn : orbitEdge b y ∉ cyclicOrderCover d₀ := by intro hy; exact ht (iff_of_true (hka.mp hx) (hkb.mp hy))
    have hy := (mem_union.mp hkb').resolve_left hn
    exact ⟨d₀,d₁,hb₀,hb₁,hd,hcov',hx,hy⟩
  · have hy : orbitEdge b y ∈ cyclicOrderCover d₀ := by
      by_contra hy
      exact ht (iff_of_false (fun h=>hx (hka.mpr h)) (fun h=>hy (hkb.mpr h)))
    have hx' := (mem_union.mp hka').resolve_left hx
    refine ⟨d₁,d₀,hb₁,hb₀,hd.symm,?_,hx',hy⟩
    rw [union_comm]
    exact hcov'

theorem pair_cycles_keyed_one_unit (k : ℕ) (hk : 0 < k) (hu : OneUnitAt k)
    (a b x y : V k)
    (ha : a ∈ positiveLengths (4*k+1)) (hb : b ∈ positiveLengths (4*k+1))
    (hab : a ≠ b) (hunit : IsUnit a ∨ IsUnit b) :
    ∃ cₐ cᵦ : V k → V k, Function.Bijective cₐ ∧ Function.Bijective cᵦ ∧
      Disjoint (cyclicOrderCover cₐ) (cyclicOrderCover cᵦ) ∧
      cyclicOrderCover cₐ ∪ cyclicOrderCover cᵦ = edgeCover {a,b} ∧
      orbitEdge a x ∈ cyclicOrderCover cₐ ∧ orbitEdge b y ∈ cyclicOrderCover cᵦ := by
  have hneg : a ≠ -b := fun he => positiveLengths_noOpposite b hb (he ▸ ha)
  exact pair_cycles_keyed_of_decomposition k hk a b x y ha hb hab
    (hu a b (positive_nonzero ha) (positive_nonzero hb) hab hneg hunit)

#print axioms pair_cycles_keyed_of_decomposition
#print axioms pair_cycles_keyed_one_unit
end CompositeOneUnitKeyed
