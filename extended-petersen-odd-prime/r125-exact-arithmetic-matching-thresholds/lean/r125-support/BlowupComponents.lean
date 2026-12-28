/- SPDX-License-Identifier: MIT -/
import UniversalThreshold
namespace BlowupComponents
open SimpleGraph
noncomputable section

def Isolated {A : Type*} (H : SimpleGraph A) (a : A) : Prop :=
  ∀ b, ¬H.Adj a b

theorem isolated_reachable {A : Type*} {H : SimpleGraph A} {a b : A}
    (h : Isolated H a) (hr : H.Reachable a b) : a=b := by
  by_contra hn
  obtain ⟨c,hc⟩ := hr.nonempty_neighborSet_left hn
  exact h c hc

theorem iso_supp {A : Type*} {H : SimpleGraph A} {a : A} (h : Isolated H a) :
    (H.connectedComponentMk a).supp = {a} := by
  ext b
  constructor
  · intro hb
    exact (isolated_reachable h (ConnectedComponent.eq.mp hb).symm).symm
  · intro hb
    have : b=a := hb
    subst b
    rfl

theorem reach_noniso {A V : Type*} (H : SimpleGraph A) {f : V→A}
    (hf : Function.Surjective f) {x y : V} (hx : ¬Isolated H (f x))
    (hr : H.Reachable (f x) (f y)) : (H.comap f).Reachable x y := by
  classical
  have hy : ¬Isolated H (f y) := by
    intro h
    exact hx ((isolated_reachable h hr.symm) ▸ h)
  let g : A→V := fun a => (hf a).choose
  have hg : ∀ a, f (g a)=a := fun a => (hf a).choose_spec
  let hom : H →g H.comap f :=
    ⟨g,fun {_ _} hab => by simpa only [comap_adj,hg] using hab⟩
  have aux (v : V) (hv : ¬Isolated H (f v)) :
      (H.comap f).Reachable v (g (f v)) := by
    simp only [Isolated,not_forall,not_not] at hv
    obtain ⟨b,hb⟩ := hv
    have h1 : (H.comap f).Adj v (g b) := by simpa only [comap_adj,hg]
    have h2 : (H.comap f).Adj (g b) (g (f v)) := by
      simpa only [comap_adj,hg] using hb.symm
    exact h1.reachable.trans h2.reachable
  have hm : (H.comap f).Reachable (g (f x)) (g (f y)) := hr.map hom
  exact (aux x hx).trans (hm.trans (aux y hy).symm)

theorem reach_iff_noniso {A V : Type*} (H : SimpleGraph A) {f : V→A}
    (hf : Function.Surjective f) {x y : V} (hx : ¬Isolated H (f x)) :
    (H.comap f).Reachable x y ↔ H.Reachable (f x) (f y) :=
  ⟨fun h => h.map (SimpleGraph.Hom.comap f H),reach_noniso H hf hx⟩

/-- For a nonisolated type, its lifted component consists of precisely the
vertices whose types are in its type component. -/
theorem noniso_supp {A V : Type*} (H : SimpleGraph A) {f : V→A}
    (hf : Function.Surjective f) {x : V} (hx : ¬Isolated H (f x)) :
    ((H.comap f).connectedComponentMk x).supp =
      f ⁻¹' (H.connectedComponentMk (f x)).supp := by
  ext y
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_preimage,ConnectedComponent.eq]
  rw [reachable_comm]
  rw [reach_iff_noniso H hf hx,reachable_comm]

theorem iso_lift_supp {A V : Type*} (H : SimpleGraph A) {f : V→A} {x : V}
    (hx : Isolated H (f x)) :
    ((H.comap f).connectedComponentMk x).supp = {x} :=
  iso_supp (fun y => hx (f y))

#print axioms isolated_reachable
#print axioms iso_supp
#print axioms reach_noniso
#print axioms reach_iff_noniso
#print axioms noniso_supp
#print axioms iso_lift_supp
end
end BlowupComponents
