import CompositeHamiltonRotate
import CompositeOrbitSeparation
import CompositeDoubleLoop

namespace CompositePairCycles
open Finset EPGOrbit EPGGeneral CompositeDoubleLoop
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Explicit external BFM interface: the four-regular connected double-loop
Cayley graph has two bijectively enumerated Hamilton cycles whose edge
sets partition the actual simple graph. This is a hypothesis, not an axiom. -/
def BFMAt (k : ℕ) : Prop :=
  ∀ a b : V k, (doubleLoop a b).Connected →
    (∀ x, doubleLoopDegree a b x=4) →
    ∃ c₀ c₁ : V k → V k, Function.Bijective c₀ ∧ Function.Bijective c₁ ∧
      Disjoint (cyclicOrderCover c₀) (cyclicOrderCover c₁) ∧
      ((cyclicOrderCover c₀ ∪ cyclicOrderCover c₁ : Finset (Sym2 (V k))) : Set (Sym2 (V k))) =
        (doubleLoop a b).edgeSet

theorem positive_nonzero {k : ℕ} {a : V k} (ha : a ∈ positiveLengths (4*k+1)) : a ≠ 0 := by
  intro he
  subst a
  exact positiveLengths_noOpposite (0 : V k) ha (by simpa using ha)

theorem doubleLoop_edgeSet_eq {k : ℕ} {a b : V k}
    (ha : a ∈ positiveLengths (4*k+1)) (hb : b ∈ positiveLengths (4*k+1)) :
    (doubleLoop a b).edgeSet = (edgeCover {a,b} : Set (Sym2 (V k))) := by
  ext e
  refine Sym2.ind ?_ e
  intro x y
  rw [SimpleGraph.mem_edgeSet]
  change (doubleLoop a b).Adj x y ↔ s(x,y) ∈ edgeCover {a,b}
  rw [doubleLoop_adj_iff a b x y (positive_nonzero ha) (positive_nonzero hb),edgeCover_mem_iff]
  simp only [mem_insert,mem_singleton]
  tauto

/-- BFM is applicable to an actual gcd-compatible positive-length pair:
we discharge connectivity, regularity, and exact double-loop edge-set. -/
theorem pair_cycles_base (k : ℕ) (bfm : BFMAt k) (a b : V k)
    (ha : a ∈ positiveLengths (4*k+1)) (hb : b ∈ positiveLengths (4*k+1))
    (hab : a ≠ b) (hg : (4*k+1).gcd (a.val.gcd b.val)=1) :
    ∃ c₀ c₁ : V k → V k, Function.Bijective c₀ ∧ Function.Bijective c₁ ∧
      Disjoint (cyclicOrderCover c₀) (cyclicOrderCover c₁) ∧
      cyclicOrderCover c₀ ∪ cyclicOrderCover c₁ = edgeCover {a,b} := by
  have hna := positive_nonzero ha
  have hnb := positive_nonzero hb
  have haa : a ≠ -a := fun he => positiveLengths_noOpposite a ha (he ▸ ha)
  have hbb : b ≠ -b := fun he => positiveLengths_noOpposite b hb (he ▸ hb)
  have hab' : a ≠ -b := fun he => positiveLengths_noOpposite b hb (he ▸ ha)
  have hconn := doubleLoop_connected a b hna hnb hg
  have hreg : ∀ x, doubleLoopDegree a b x=4 :=
    fun x => doubleLoop_degree a b x hna hnb haa hbb hab hab'
  obtain ⟨c₀,c₁,hc₀,hc₁,hdis,hcover⟩ := bfm a b hconn hreg
  rw [doubleLoop_edgeSet_eq ha hb] at hcover
  exact ⟨c₀,c₁,hc₀,hc₁,hdis,Finset.coe_injective hcover⟩

/-- Translating a cycle by -t preserves bijectivity. -/
theorem translate_cycle_bijective {k : ℕ} {c : V k → V k}
    (hc : Function.Bijective c) (t : V k) :
    Function.Bijective (fun z => c z-t) := by
  constructor
  · intro x y h
    exact hc.injective (sub_left_inj.mp h)
  · intro y
    obtain ⟨z,hz⟩ := hc.surjective (y+t)
    exact ⟨z,by change c z-t=y; rw [hz]; abel⟩

theorem translated_cycle_mem {k : ℕ} (c : V k → V k) (t x y : V k) :
    s(x,y) ∈ cyclicOrderCover (fun z => c z-t) ↔
      s(x+t,y+t) ∈ cyclicOrderCover c := by
  simp only [cyclicOrderCover,mem_image,mem_univ,true_and,Sym2.eq_iff]
  constructor
  · rintro ⟨z,h|h⟩
    · exact ⟨z,Or.inl ⟨by linear_combination h.1,by linear_combination h.2⟩⟩
    · exact ⟨z,Or.inr ⟨by linear_combination h.1,by linear_combination h.2⟩⟩
  · rintro ⟨z,h|h⟩
    · exact ⟨z,Or.inl ⟨by linear_combination h.1,by linear_combination h.2⟩⟩
    · exact ⟨z,Or.inr ⟨by linear_combination h.1,by linear_combination h.2⟩⟩

theorem translated_cycle_orbit_mem {k : ℕ} (c : V k → V k) (t a x : V k) :
    orbitEdge a x ∈ cyclicOrderCover (fun z => c z-t) ↔
      orbitEdge a (x+t) ∈ cyclicOrderCover c := by
  rw [orbitEdge,translated_cycle_mem,translated_rep_eq]

theorem translated_pair_partition {k : ℕ} (c₀ c₁ : V k → V k) (t a b : V k)
    (hdis : Disjoint (cyclicOrderCover c₀) (cyclicOrderCover c₁))
    (hcov : cyclicOrderCover c₀ ∪ cyclicOrderCover c₁ = edgeCover {a,b}) :
    Disjoint (cyclicOrderCover (fun z => c₀ z-t)) (cyclicOrderCover (fun z => c₁ z-t)) ∧
      cyclicOrderCover (fun z => c₀ z-t) ∪ cyclicOrderCover (fun z => c₁ z-t) = edgeCover {a,b} := by
  constructor
  · apply disjoint_left.mpr
    intro e
    refine Sym2.ind ?_ e
    intro x y h₀ h₁
    exact disjoint_left.mp hdis ((translated_cycle_mem c₀ t x y).mp h₀)
      ((translated_cycle_mem c₁ t x y).mp h₁)
  · ext e
    refine Sym2.ind ?_ e
    intro x y
    simp only [mem_union,translated_cycle_mem]
    rw [← mem_union,hcov,edgeCover_mem_iff,edgeCover_mem_iff]
    have h1 : y+t-(x+t)=y-x := by abel
    have h2 : x+t-(y+t)=x-y := by abel
    rw [h1,h2]

theorem cyclic_cover_card {k : ℕ} (hk : 0 < k) (c : V k → V k)
    (hc : Function.Bijective c) : (cyclicOrderCover c).card = 4*k+1 := by
  rw [←cyclicOrderEdges_cover]
  rw [List.toFinset_card_of_nodup (cyclicOrderEdges_nodup c hc.injective (by omega : 2 ≤ 4*k))]
  simp [EPGOrbit.unorderedList,cyclicOrderEdges]

/-- The key edge in each orbit belongs to a different Hamilton cycle after
one common translation and a possible swap of the two cycles. -/
theorem pair_cycles_keyed (k : ℕ) (hk : 0 < k) (bfm : BFMAt k)
    (a b x y : V k)
    (ha : a ∈ positiveLengths (4*k+1)) (hb : b ∈ positiveLengths (4*k+1))
    (hab : a ≠ b) (hg : (4*k+1).gcd (a.val.gcd b.val)=1) :
    ∃ cₐ cᵦ : V k → V k, Function.Bijective cₐ ∧ Function.Bijective cᵦ ∧
      Disjoint (cyclicOrderCover cₐ) (cyclicOrderCover cᵦ) ∧
      cyclicOrderCover cₐ ∪ cyclicOrderCover cᵦ = edgeCover {a,b} ∧
      orbitEdge a x ∈ cyclicOrderCover cₐ ∧ orbitEdge b y ∈ cyclicOrderCover cᵦ := by
  obtain ⟨c₀,c₁,h₀,h₁,hdis,hcov⟩ := pair_cycles_base k bfm a b ha hb hab hg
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

/-- A coprime length alone is a Hamilton cycle, regardless of primality of
the modulus, and automatically contains any designated edge in its orbit. -/
theorem singleton_cycle_keyed (k : ℕ) (d x : V k)
    (hg : (4*k+1).Coprime d.val) :
    ∃ c : V k → V k, Function.Bijective c ∧
      cyclicOrderCover c=edgeOrbit d ∧ orbitEdge d x ∈ cyclicOrderCover c := by
  have hu : IsUnit d := by
    rw [← ZMod.natCast_zmod_val d]
    exact (ZMod.isUnit_iff_coprime d.val (4*k+1)).mpr hg.symm
  let c := fun z : V k => z*d
  have hc : Function.Bijective c := by
    obtain ⟨u,hu⟩ := hu
    constructor
    · intro x y hh
      change x*d=y*d at hh
      rw [←hu] at hh
      exact (u.mul_left_inj).mp hh
    · intro x
      refine ⟨x*(↑u⁻¹:V k),?_⟩
      change x*(↑u⁻¹:V k)*d=x
      rw [←hu,mul_assoc,Units.inv_mul,mul_one]
  have hcov : cyclicOrderCover c=edgeOrbit d := by
    ext e
    simp only [cyclicOrderCover,edgeOrbit,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨c z,?_⟩
      unfold c orbitEdge
      rw [add_mul,one_mul]
    · rintro ⟨z,rfl⟩
      obtain ⟨w,hw⟩ := hc.surjective z
      refine ⟨w,?_⟩
      rw [←hw]
      unfold c orbitEdge
      rw [add_mul,one_mul]
  exact ⟨c,hc,hcov,by rw [hcov]; exact mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

#print axioms positive_nonzero
#print axioms doubleLoop_edgeSet_eq
#print axioms pair_cycles_base
#print axioms translate_cycle_bijective
#print axioms translated_cycle_mem
#print axioms translated_cycle_orbit_mem
#print axioms translated_pair_partition
#print axioms cyclic_cover_card
#print axioms pair_cycles_keyed
#print axioms singleton_cycle_keyed

end CompositePairCycles
