/- SPDX-License-Identifier: MIT -/
import ThreeRectangleTransport
import CompositeOddBFMActual
namespace CommonGcdOne
open Finset EPGOrbit EPGGeneral CompositePairCycles CompositeKeyedLayer
open ThreeRectangleTransport
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Two unit directions and one arbitrary distinct folded direction form
an actual marked triple via a connected pair and a separate singleton. -/
theorem keyed (k a b c:ℕ)
    (ha:a∈Icc 1 (2*k)) (hb:b∈Icc 1 (2*k)) (hc:c∈Icc 1 (2*k))
    (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (hgb:(4*k+1).gcd b=1) (hgc:(4*k+1).gcd c=1)
    (x y z:V k) : KeyedTriple k (a:V k) (b:V k) (c:V k) x y z := by
  have hk:0 < k:=by have :=(mem_Icc.mp ha).1;have :=(mem_Icc.mp ha).2;omega
  let key:ℕ → V k:=fun t=>if t=a then x else if t=b then y else z
  have hg:(4*k+1).gcd (a.gcd b)=1:=by
    have hD:((4*k+1).gcd (a.gcd b)) ∣ (4*k+1).gcd b :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    rw [hgb] at hD
    exact Nat.dvd_one.mp hD
  have hp:=keyed_pair hk (CompositeOddBFMActual.bfm_actual k hk) key ha hb hab hg
  have hs:=keyed_singleton key hc hgc
  have hsub:({a,b}:Finset ℕ)⊆Icc 1 (2*k):=by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  have hd:Disjoint ({a,b}:Finset ℕ) {c}:=by
    rw [disjoint_left]
    intro t ht ht'
    simp only [mem_insert,mem_singleton] at ht ht'
    rcases ht with rfl|rfl
    · exact hac ht'
    · exact hbc ht'
  have hU:=keyed_union key hsub (singleton_subset_iff.mpr hc) hd hp hs
  have he:({a,b}:Finset ℕ)∪{c}={a,b,c}:=by ext t;simp
  rw [he] at hU
  obtain ⟨F,hF,hK,hDis,hC⟩:=hU
  have hA:a∈({a,b,c}:Finset ℕ):=by simp
  have hB:b∈({a,b,c}:Finset ℕ):=by simp
  have hC':c∈({a,b,c}:Finset ℕ):=by simp
  refine ⟨F a,F b,F c,hF a hA,hF b hB,hF c hC',hDis a hA b hB hab,
    hDis a hA c hC' hac,hDis b hB c hC' hbc,?_,?_,?_,?_⟩
  · ext e
    rw [←show lengths k {a,b,c}={(a:V k),(b:V k),(c:V k)} by simp [lengths]]
    change e∈cyclicOrderCover (F a)∪cyclicOrderCover (F b)∪cyclicOrderCover (F c) ↔
      e∈edgeSetOf k {a,b,c}
    rw [hC]
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr (Or.inl rfl),h⟩
      · exact ⟨c,Or.inr (Or.inr rfl),h⟩
    · rintro ⟨t,(rfl|rfl|rfl),h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · simpa [key] using hK a hA
  · simpa [key,hab.symm] using hK b hB
  · simpa [key,hac.symm,hbc.symm] using hK c hC'

#print axioms keyed
end CommonGcdOne
