/- SPDX-License-Identifier: MIT -/
import SymmetricSupportCount
import Mathlib.Data.ZMod.Basic

namespace SymmetricSupportQuotient
open Finset SymmetricSupportCount

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

/-- For any quotient with no nontrivial 2-torsion, centered red matching
obeys the stated quotient-zero direction quota. Direction signs are arbitrary. -/
theorem hom_quota (φ : V →+ W) (h₂ : ∀ w : W,w+w=0 → w=0)
    (red blue : I×Bool→V) (dR dB : I→V)
    (hr : Function.Injective red) (hb : Function.Injective blue)
    (he : Set.range red=Set.range blue)
    (hc : ∀ i,red (i,true)= -red (i,false))
    (hR : ∀ i,dR i=red (i,true)-red (i,false) ∨ dR i=red (i,false)-red (i,true))
    (hB : ∀ i,dB i=blue (i,true)-blue (i,false) ∨ dB i=blue (i,false)-blue (i,true)) :
    2*((univ : Finset I).filter (fun i=>φ (dR i)=0)).card≤
      Fintype.card I+((univ : Finset I).filter (fun i=>φ (dB i)=0)).card := by
  have hz (i : I) : φ (red (i,false))=0 ↔ φ (red (i,true))=0 := by
    rw [hc i,map_neg,neg_eq_zero]
  have hred : sideSet (fun x=>φ x=0) red false=(univ : Finset I).filter (fun i=>φ (dR i)=0) := by
    ext i
    simp only [sideSet,mem_filter,mem_univ,true_and]
    rcases hR i with h|h
    · rw [h,hc i,map_sub,map_neg]
      have hneg : -φ (red (i,false)) - φ (red (i,false))= -(φ (red (i,false))+φ (red (i,false))) := by abel
      rw [hneg]
      constructor
      · intro he
        simp [he]
      · intro he
        exact h₂ _ (neg_eq_zero.mp he)
    · rw [h,hc i,map_sub,map_neg,sub_neg_eq_add]
      exact ⟨fun h=>by simp [h],h₂ _⟩
  rw [←hred]
  exact centered_quota (fun x=>φ x=0) red blue hr hb he hz _
    (fun i h₀ h₁=>mem_filter.mpr ⟨mem_univ _,by rcases hB i with h|h <;> simp [h,h₀,h₁]⟩)

/-- Specialization to the quotient Z/3Z for n divisible by three. -/
theorem mod3_quota {n : ℕ} (hn : 3∣n)
    (red blue : I×Bool→ZMod n) (dR dB : I→ZMod n)
    (hr : Function.Injective red) (hb : Function.Injective blue)
    (he : Set.range red=Set.range blue)
    (hc : ∀ i,red (i,true)= -red (i,false))
    (hR : ∀ i,dR i=red (i,true)-red (i,false) ∨ dR i=red (i,false)-red (i,true))
    (hB : ∀ i,dB i=blue (i,true)-blue (i,false) ∨ dB i=blue (i,false)-blue (i,true)) :
    let φ := ZMod.castHom hn (ZMod 3)
    2*((univ : Finset I).filter (fun i=>φ (dR i)=0)).card≤
      Fintype.card I+((univ : Finset I).filter (fun i=>φ (dB i)=0)).card := by
  dsimp only
  exact hom_quota (ZMod.castHom hn (ZMod 3)).toAddMonoidHom (by decide) red blue dR dB hr hb he hc hR hB

#print axioms hom_quota
#print axioms mod3_quota
end SymmetricSupportQuotient
