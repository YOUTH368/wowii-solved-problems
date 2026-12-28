/- SPDX-License-Identifier: MIT -/
import TranslationPacking
import KeyFromBlocks
import UniversalKeyModuli

namespace TranslationKey
open Finset TranslationDegrees TranslationPacking EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG KeyFromBlocks
abbrev V (k : ℕ) := ZMod (4*k+1)

theorem translated_edge {k:ℕ} (g x y d : V k)
    (h : s(x,y)∈edgeOrbit d) : s(g+x,g+y)∈edgeOrbit d := by
  rw [edgeOrbit_mem_iff] at h ⊢
  rcases h with h|h
  · left
    calc g+y-(g+x)=y-x := by abel
      _=d := h
  · right
    calc g+x-(g+y)=x-y := by abel
      _=d := h

/-- The A-side of the translated-support hypergraph consists of the
block tags. A perfect matching on those tags produces the actual
equal-support rainbow key, with no probabilistic theorem assumed. -/
theorem key_of_aperfect (k : ℕ) (B : Type*) [Fintype B] [DecidableEq B] (I : B→Type*)
    [Fintype (Σ b,I b)] (hc : Fintype.card (Σ b,I b)=k)
    (d : ∀ b : B,Bool→I b→V k)
    (hi : Function.Injective (fun p : Bool×(Σ b,I b)=>blockDirection d p.1 p.2))
    (hmem : ∀ c i,blockDirection d c i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ c i,blockDirection d c i=x)
    (m : ∀ b : B,Bool→I b×Bool→V k)
    (hm : ∀ b c,Function.Injective (m b c))
    (he : ∀ b,Set.range (m b false)=Set.range (m b true))
    (hkey : ∀ b c i,s(m b c (i,false),m b c (i,true))∈edgeOrbit (d b c i))
    (U : B→Finset (V k))
    (hU : ∀ b,(U b : Set (V k))=Set.range (m b false))
    (P : Finset (B×V k)) (hP : APerfect U P) :
    Nonempty (ActualMatchingKey.Key k (univ.image (blockDirection d false))) := by
  classical
  obtain ⟨g,hg⟩:=placements_of_aperfect U P hP
  let m' : ∀ b:B,Bool→I b×Bool→V k := fun b c p=>g b+m b c p
  have hm' (b:B) (c:Bool) : Function.Injective (m' b c) := by
    intro p q hp
    exact hm b c (add_left_cancel hp)
  have hr (b:B) (c:Bool) : Set.range (m' b c)=(shifted (U b) (g b):Set (V k)) := by
    have hU' : (U b : Set (V k))=Set.range (m b c) := by
      cases c
      · exact hU b
      · exact (hU b).trans (he b)
    ext x
    change (∃ p,m' b c p=x) ↔ x∈shifted (U b) (g b)
    rw [shifted,mem_image]
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨m b c p,?_,rfl⟩
      change m b c p∈(U b : Set (V k))
      rw [hU']
      exact ⟨p,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      change y∈(U b : Set (V k)) at hy
      rw [hU'] at hy
      obtain ⟨p,rfl⟩:=hy
      exact ⟨p,rfl⟩
  have he' (b:B) : Set.range (m' b false)=Set.range (m' b true) := by rw [hr,hr]
  have hd (b b':B) (hne:b≠b') :
      Disjoint (Set.range (m' b false)) (Set.range (m' b' false)) := by
    rw [hr,hr]
    exact Set.disjoint_left.mpr (fun _ hx hy=>Finset.disjoint_left.mp (hg b b' hne) hx hy)
  exact key_of_disjoint_blocks k B I hc d hi hmem honto m' hm' he' hd
    (fun b c i=>translated_edge (g b) _ _ _ (hkey b c i))

theorem class1_of_aperfect (k : ℕ) (hk : 0<k) (B : Type*) [Fintype B] [DecidableEq B] (I : B→Type*)
    [Fintype (Σ b,I b)] (hc : Fintype.card (Σ b,I b)=k)
    (d : ∀ b : B,Bool→I b→V k)
    (hi : Function.Injective (fun p : Bool×(Σ b,I b)=>blockDirection d p.1 p.2))
    (hmem : ∀ c i,blockDirection d c i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ c i,blockDirection d c i=x)
    (m : ∀ b : B,Bool→I b×Bool→V k)
    (hm : ∀ b c,Function.Injective (m b c))
    (he : ∀ b,Set.range (m b false)=Set.range (m b true))
    (hkey : ∀ b c i,s(m b c (i,false),m b c (i,true))∈edgeOrbit (d b c i))
    (U : B→Finset (V k))
    (hU : ∀ b,(U b : Set (V k))=Set.range (m b false))
    (P : Finset (B×V k)) (hP : APerfect U P)
    (hmod : (4*k+1).Prime ∨
      ((4*k+1).primeFactors.card≤4 ∧ ∀ p∈(4*k+1).primeFactors,5≤p) ∨
      ((4*k+1).primeFactors.card≤3 ∧ UniversalKeyModuli.LayerCap3 k (univ.image (blockDirection d false))) ∨
      (∃ q : ℕ,q.Prime ∧ 7≤q ∧ 4*k+1=3*q)) :
    HasChromaticIndex (extendedPetersen (univ.image (blockDirection d false))) (2*k+1) := by
  obtain ⟨K⟩ := key_of_aperfect k B I hc d hi hmem honto m hm he hkey U hU P hP
  exact UniversalKeyModuli.key_class1_of_modulus k hk K hmod

#print axioms translated_edge
#print axioms key_of_aperfect
#print axioms class1_of_aperfect
end TranslationKey
