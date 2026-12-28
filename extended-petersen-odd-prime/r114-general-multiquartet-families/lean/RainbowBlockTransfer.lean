/- SPDX-License-Identifier: MIT -/
import RainbowBlockUnion
import EqualSupportMatching

namespace RainbowBlockTransfer
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG RainbowBlockUnion
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Reindex an arbitrary finite type containing exactly k slots; no
ordering assumption on the slots is needed for an equal-support key. -/
theorem matching_factors_of_card (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (J : Type*) [Fintype J] (hc : Fintype.card J=k)
    (d : Bool→J→V k)
    (hi : Function.Injective (fun p : Bool×J=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (m : Bool→J×Bool→V k) (hm : ∀ b,Function.Injective (m b))
    (he : Set.range (m false)=Set.range (m true))
    (hkey : ∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (univ.image (d false))) (2*k+1) := by
  classical
  let e : Fin k≃J := Fintype.equivOfCardEq (by simpa using hc.symm)
  let ep : Fin k×Bool≃J×Bool := Equiv.prodCongr e (Equiv.refl _)
  let ed : Bool×Fin k≃Bool×J := Equiv.prodCongr (Equiv.refl _) e
  let d' : Bool→Fin k→V k := fun b i=>d b (e i)
  let m' : Bool→Fin k×Bool→V k := fun b=>m b ∘ ep
  have hi' : Function.Injective (fun p : Bool×Fin k=>d' p.1 p.2) :=
    hi.comp ed.injective
  have hmem' : ∀ b i,d' b i∈positiveLengths (4*k+1) := fun b i=>hmem b (e i)
  have ho' : ∀ x∈positiveLengths (4*k+1),∃ b i,d' b i=x := by
    intro x hx
    obtain ⟨b,i,hi⟩:=honto x hx
    exact ⟨b,e.symm i,by simpa [d'] using hi⟩
  have hm' (b : Bool) : Function.Injective (m' b) := (hm b).comp ep.injective
  have hr (b : Bool) : Set.range (m' b)=Set.range (m b) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨ep i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨ep.symm i,by simp [m']⟩
  have he' : Set.range (m' false)=Set.range (m' true) := by rw [hr,hr,he]
  have hk' : ∀ b i,s(m' b (i,false),m' b (i,true))∈edgeOrbit (d' b i) :=
    fun b i=>hkey b (e i)
  have hl : slotLengthSet (d' false)=univ.image (d false) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩:=mem_image.mp hz
      exact mem_image.mpr ⟨e i,mem_univ _,rfl⟩
    · intro hz
      obtain ⟨i,_,rfl⟩:=mem_image.mp hz
      exact mem_image.mpr ⟨e.symm i,mem_univ _,by simp [d']⟩
  rw [←hl]
  exact EqualSupportMatching.semiprime_matching_factors k q hq hq7 hn d' hi' hmem' ho' m' hm' he' hk'

def blockDirection {B : Type*} {I:B→Type*} {k : ℕ}
    (d : ∀ b : B,Bool→I b→V k) (c : Bool) (i : Σ b,I b) : V k := d i.1 c i.2

/-- Disjoint colored blocks with a full global rainbow length partition
can be assembled directly into the actual semiprime EPG graph. -/
theorem disjoint_blocks_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (B : Type*) (I : B→Type*)
    [Fintype (Σ b,I b)] (hc : Fintype.card (Σ b,I b)=k)
    (d : ∀ b : B,Bool→I b→V k)
    (hi : Function.Injective (fun p : Bool×(Σ b,I b)=>blockDirection d p.1 p.2))
    (hmem : ∀ c i,blockDirection d c i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ c i,blockDirection d c i=x)
    (m : ∀ b : B,Bool→I b×Bool→V k)
    (hm : ∀ b c,Function.Injective (m b c))
    (he : ∀ b,Set.range (m b false)=Set.range (m b true))
    (hd : ∀ b b',b≠b'→Disjoint (Set.range (m b false)) (Set.range (m b' false)))
    (hkey : ∀ b c i,s(m b c (i,false),m b c (i,true))∈edgeOrbit (d b c i)) :
    HasFactors (extendedPetersen (univ.image (blockDirection d false))) (2*k+1) :=
  matching_factors_of_card k q hq hq7 hn _ hc (blockDirection d) hi hmem honto
    (blockMatch m) (block_injective m hm he hd) (block_equal_support m he)
    (fun c i=>hkey i.1 c i.2)

#print axioms matching_factors_of_card
#print axioms disjoint_blocks_factors
end RainbowBlockTransfer
