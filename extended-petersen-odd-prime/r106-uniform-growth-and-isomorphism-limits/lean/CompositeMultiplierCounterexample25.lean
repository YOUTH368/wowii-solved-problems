/- SPDX-License-Identifier: MIT -/
import CompositeEPGLayerPreservation

/-! Concrete small illustration of the known non-squarefree limitation of
circulant multiplier classification. All finite decisions are kernel checked. -/
namespace CompositeMultiplierCounterexample25
open Finset EPGOrbit EPGGraph CompositeEPGLayerPreservation CompositeMultiplierCandidates

abbrev V25 := ZMod 25

def R25 : Finset V25 := {1,4,5,6,9,11}
def S25 : Finset V25 := {1,4,6,9,10,11}
def f25 (x : V25) : V25 := ((x.val%5 + 5*((2*(x.val/5))%5):ℕ):V25)
def g25 (x : V25) : V25 := ((x.val%5 + 5*((3*(x.val/5))%5):ℕ):V25)

set_option maxRecDepth 100000 in
theorem f25_left : ∀ x : V25, g25 (f25 x)=x := by decide
set_option maxRecDepth 100000 in
theorem f25_right : ∀ x : V25, f25 (g25 x)=x := by decide

def e25 : V25 ≃ V25 := ⟨f25,g25,f25_left,f25_right⟩

theorem R25_positive : R25⊆positiveLengths 25 := by decide
theorem S25_positive : S25⊆positiveLengths 25 := by decide
theorem R25_card : R25.card=6 := by decide
theorem S25_card : S25.card=6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem all_adj25 : ∀ (b c : Bool) (x y : V25),
    ((b=c ∧ (y-x∈sideLengths R25 b ∨ x-y∈sideLengths R25 b)) ∨ (b≠c ∧ x=y)) ↔
    ((b=c ∧ (f25 y-f25 x∈sideLengths S25 b ∨ f25 x-f25 y∈sideLengths S25 b)) ∨ (b≠c ∧ f25 x=f25 y)) := by decide

theorem circulant25_iso : Nonempty (circulantGraph (k:=6) R25 R25_positive ≃g circulantGraph (k:=6) S25 S25_positive) := by
  refine ⟨{toEquiv:=e25,map_rel_iff':=?_}⟩
  intro x y
  simpa [circulantGraph,e25,sideLengths] using (all_adj25 false false x y).symm

theorem epg25_iso : Nonempty (extendedPetersen R25 ≃g extendedPetersen S25) := by
  refine ⟨{toEquiv:=Equiv.prodCongr (Equiv.refl Bool) e25,map_rel_iff':=?_}⟩
  rintro ⟨b,x⟩ ⟨c,y⟩
  change (extendedPetersen S25).Adj (b,f25 x) (c,f25 y) ↔ (extendedPetersen R25).Adj (b,x) (c,y)
  rw [extendedPetersen_adj_iff S25_positive,extendedPetersen_adj_iff R25_positive]
  exact (all_adj25 b c x y).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem no_multiplier25_raw : ∀ a : V25,
    S25 ≠ R25.image (fun x=>foldLength (a*x)) ∧
    S25 ≠ positiveLengths 25 \ R25.image (fun x=>foldLength (a*x)) := by decide

theorem no_multiplier25 (u : V25ˣ) (b : Bool) : S25≠candidateOf u b R25 := by
  cases b
  · exact (no_multiplier25_raw (u:V25)).1
  · exact (no_multiplier25_raw (u:V25)).2

theorem multiplier_property25_false : ¬CirculantMultiplierProperty 6 := by
  intro h
  obtain ⟨u,hu⟩ := h R25 S25 R25_positive S25_positive R25_card S25_card circulant25_iso
  exact no_multiplier25 u false hu

theorem hr_property25_false : ¬CompositeIsomorphismQuotient.HRMultiplierProperty 25 6 := by
  intro h
  obtain ⟨u,b,hu⟩ := h R25 S25 R25_positive S25_positive R25_card S25_card epg25_iso
  exact no_multiplier25 u b hu

#print axioms f25_left
#print axioms f25_right
#print axioms all_adj25
#print axioms circulant25_iso
#print axioms epg25_iso
#print axioms no_multiplier25_raw
#print axioms no_multiplier25
#print axioms multiplier_property25_false
#print axioms hr_property25_false
end CompositeMultiplierCounterexample25
