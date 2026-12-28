/- SPDX-License-Identifier: MIT -/
import ThreeRectangleKeying
import CompositeOddPairPrimitives

namespace ThreeRectangleTransport
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Three distinct key edges lie in the three respective factors of an exact
Hamilton partition; no assumptions on the starting origins. -/
def KeyedTriple (k : ℕ) (a b c x y z : V k) : Prop :=
  ∃ A D E : V k→V k, Function.Bijective A ∧ Function.Bijective D ∧ Function.Bijective E ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover D) ∧
    Disjoint (cyclicOrderCover A) (cyclicOrderCover E) ∧
    Disjoint (cyclicOrderCover D) (cyclicOrderCover E) ∧
    cyclicOrderCover A ∪ cyclicOrderCover D ∪ cyclicOrderCover E=edgeCover {a,b,c} ∧
    orbitEdge a x∈cyclicOrderCover A ∧ orbitEdge b y∈cyclicOrderCover D ∧ orbitEdge c z∈cyclicOrderCover E

theorem orbit_neg (k : ℕ) (d x : V k) : orbitEdge (-d) x=orbitEdge d (x-d) := by
  apply (orbitEdge_eq_iff _ _ _ _).mpr
  right
  exact ⟨by abel,rfl⟩

theorem cover_neg_second (k : ℕ) (a b c : V k) : edgeCover {a,-b,c}=edgeCover {a,b,c} := by
  ext e
  refine Sym2.ind ?_ e
  intro x y
  rw [edgeCover_mem_iff,edgeCover_mem_iff]
  simp only [mem_insert,mem_singleton]
  have h₁ : y-x= -b ↔ x-y=b := by constructor <;> intro h <;> linear_combination -h
  have h₂ : x-y= -b ↔ y-x=b := by constructor <;> intro h <;> linear_combination -h
  rw [h₁,h₂]
  tauto

theorem triple_neg_second (k : ℕ) (a b c x y z : V k) (h : KeyedTriple k a (-b) c x (y+b) z) :
    KeyedTriple k a b c x y z := by
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hx,hy,hz⟩:=h
  rw [cover_neg_second] at hcov
  have hh : orbitEdge (-b) (y+b)=orbitEdge b y := by rw [orbit_neg];simp
  rw [hh] at hy
  exact ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hx,hy,hz⟩

theorem triple_swap_last (k : ℕ) (a b c x y z : V k) (h : KeyedTriple k a c b x z y) :
    KeyedTriple k a b c x y z := by
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hx,hz,hy⟩:=h
  refine ⟨A,E,D,hA,hE,hD,hAE,hAD,hDE.symm,?_,hx,hy,hz⟩
  rw [union_assoc,union_comm (cyclicOrderCover E),←union_assoc,hcov]
  congr 1
  ext d
  simp only [mem_insert,mem_singleton]
  tauto

theorem triple_neg_third (k : ℕ) (a b c x y z : V k) (h : KeyedTriple k a b (-c) x y (z+c)) :
    KeyedTriple k a b c x y z :=
  triple_swap_last k a b c x y z
    (triple_neg_second k a c b x z y
      (triple_swap_last k a (-c) b x (z+c) y h))

/-- Unit multiplication transports all three cycle enumerations and all
specified edges at once. -/
theorem triple_scale (k : ℕ) (u : (V k)ˣ) (a b c x y z : V k) (h : KeyedTriple k a b c x y z) :
    KeyedTriple k (a*(u:V k)) (b*(u:V k)) (c*(u:V k))
      (x*(u:V k)) (y*(u:V k)) (z*(u:V k)) := by
  obtain ⟨A,D,E,hA,hD,hE,hAD,hAE,hDE,hcov,hx,hy,hz⟩:=h
  let A' := fun t=>A t*(u:V k)
  let D' := fun t=>D t*(u:V k)
  let E' := fun t=>E t*(u:V k)
  have hb := CompositeOddPairPrimitives.mulUnit_bijective (k:=4*k) u
  have hdis (F G : V k→V k) (hf : Disjoint (cyclicOrderCover F) (cyclicOrderCover G)) :
      Disjoint (cyclicOrderCover (fun t=>F t*(u:V k))) (cyclicOrderCover (fun t=>G t*(u:V k))) := by
    apply disjoint_left.mpr
    intro e
    refine Sym2.ind ?_ e
    intro p q hp hq
    obtain ⟨p,rfl⟩:=hb.surjective p
    obtain ⟨q,rfl⟩:=hb.surjective q
    exact disjoint_left.mp hf ((CompositeOddPairPrimitives.mulUnit_cycle_mem (k:=4*k) u F p q).mp hp)
      ((CompositeOddPairPrimitives.mulUnit_cycle_mem (k:=4*k) u G p q).mp hq)
  refine ⟨A',D',E',hb.comp hA,hb.comp hD,hb.comp hE,hdis A D hAD,hdis A E hAE,hdis D E hDE,?_,?_,?_,?_⟩
  · ext e
    refine Sym2.ind ?_ e
    intro p q
    obtain ⟨p,rfl⟩:=hb.surjective p
    obtain ⟨q,rfl⟩:=hb.surjective q
    change s(p*(u:V k),q*(u:V k)) ∈ cyclicOrderCover A'∪cyclicOrderCover D'∪cyclicOrderCover E' ↔ _
    simp only [A',D',E',mem_union,CompositeOddPairPrimitives.mulUnit_cycle_mem]
    rw [←mem_union,←mem_union,hcov,edgeCover_mem_iff,edgeCover_mem_iff]
    simp only [mem_insert,mem_singleton,←sub_mul,u.mul_left_inj]
  · rw [orbitEdge,←add_mul]
    exact (CompositeOddPairPrimitives.mulUnit_cycle_mem (k:=4*k) u A x (x+a)).mpr hx
  · rw [orbitEdge,←add_mul]
    exact (CompositeOddPairPrimitives.mulUnit_cycle_mem (k:=4*k) u D y (y+b)).mpr hy
  · rw [orbitEdge,←add_mul]
    exact (CompositeOddPairPrimitives.mulUnit_cycle_mem (k:=4*k) u E z (z+c)).mpr hz

#print axioms orbit_neg
#print axioms cover_neg_second
#print axioms triple_neg_second
#print axioms triple_swap_last
#print axioms triple_neg_third
#print axioms triple_scale
end ThreeRectangleTransport
