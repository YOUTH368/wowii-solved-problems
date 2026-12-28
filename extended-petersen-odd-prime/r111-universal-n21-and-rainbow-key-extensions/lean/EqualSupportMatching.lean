/- SPDX-License-Identifier: MIT -/
import EqualSupportKeyTransfer

namespace EqualSupportMatching
open Set EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open EqualSupportKeyTransfer EqualSupportKeyPaths
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- Arbitrary injective endpoint assignments on the same support admit
a common support enumeration with independent reindexing on each layer. -/
theorem represent_equal_support {k : ℕ} {W : Type*}
    (m : Bool → Fin k × Bool → W)
    (hm : ∀ b,Function.Injective (m b)) (hR : range (m false)=range (m true)) :
    ∃ f : Fin (2*k)→W, Function.Injective f ∧
      ∃ e : Bool → Fin k × Bool ≃ Fin (2*k),∀ b p,f (e b p)=m b p := by
  classical
  let f : Fin (2*k)→W := m false ∘ (sidePosEquiv k false).symm
  have hf : Function.Injective f := (hm false).comp (sidePosEquiv k false).symm.injective
  have hF : range f=range (m false) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(sidePosEquiv k false).symm p,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨sidePosEquiv k false p,by simp [f]⟩
  have hs (b : Bool) : range (m b)=range f := by
    cases b
    · exact hF.symm
    · exact hR.symm.trans hF.symm
  let g (b : Bool) (p : Fin k × Bool) : {v : W // v∈range f} :=
    ⟨m b p,by rw [←hs b]; exact ⟨p,rfl⟩⟩
  have hG (b : Bool) : Function.Bijective (g b) := by
    constructor
    · intro p r he
      exact hm b (congrArg Subtype.val he)
    · rintro ⟨v,hv⟩
      rw [←hs b] at hv
      obtain ⟨p,hp⟩ := hv
      exact ⟨p,Subtype.ext hp⟩
  let e (b : Bool) := (Equiv.ofBijective (g b) (hG b)).trans (supportEquiv f hf).symm
  refine ⟨f,hf,e,?_⟩
  intro b p
  have he : supportEquiv f hf (e b p) = g b p := by
    change supportEquiv f hf ((supportEquiv f hf).symm (g b p))=g b p
    exact Equiv.apply_symm_apply _ _
  exact congrArg Subtype.val he

/-- Each m b lists the two endpoints of every chosen key edge on that
layer. No repeated endpoint, identical support, and one edge per length
are the only key requirements: no single alternating cyclic order. -/
theorem semiprime_matching_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7≤q)
    (hn : 4*k+1=3*q) (d : Bool→Fin k→V k)
    (hi : Function.Injective (fun p : Bool×Fin k=>d p.1 p.2))
    (hmem : ∀ b i,d b i∈positiveLengths (4*k+1))
    (honto : ∀ x∈positiveLengths (4*k+1),∃ b i,d b i=x)
    (m : Bool→Fin k×Bool→V k) (hm : ∀ b,Function.Injective (m b))
    (hR : range (m false)=range (m true))
    (hkey : ∀ b i,s(m b (i,false),m b (i,true))∈edgeOrbit (d b i)) :
    HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1) := by
  obtain ⟨f,hf,e,he⟩ := represent_equal_support m hm hR
  apply semiprime_equal_support_factors k q hq hq7 hn d hi hmem honto f hf e
  intro b i
  change s(f (e b (i,false)),f (e b (i,true)))∈edgeOrbit (d b i)
  rw [he,he]
  exact hkey b i

#print axioms represent_equal_support
#print axioms semiprime_matching_factors
end EqualSupportMatching
