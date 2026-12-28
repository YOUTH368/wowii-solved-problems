/- SPDX-License-Identifier: MIT -/
import BlowupBounds
import Mathlib.Data.Finset.Powerset
namespace TypeGraph
open Finset SimpleGraph BlowupComponents BlowupBounds
noncomputable section

variable {α : Type*} [DecidableEq α]

def graph (T : Finset (Finset α)) (hT : ∀ A∈T,A.Nonempty) : SimpleGraph T where
  Adj a b := Disjoint a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => (hT a.val a.prop).ne_empty (disjoint_self.mp h)⟩

def meet (P S : Finset α) := P.powerset.filter (fun A => ¬Disjoint A S)

theorem mem_meet {P S A : Finset α} :
    A∈meet P S ↔ A⊆P ∧ ¬Disjoint A S := by simp [meet]

theorem meet_nonempty {P S : Finset α} : ∀ A∈meet P S,A.Nonempty := by
  intro A ha
  by_contra h
  have he : A=∅ := not_nonempty_iff_eq_empty.mp h
  exact (mem_meet.mp ha).2 (by simp [he])

theorem meet_single {P S : Finset α} (hS : S⊆P) {s : α} (hs : s∈S) :
    {s}∈meet P S := by
  apply mem_meet.mpr
  exact ⟨singleton_subset_iff.mpr (hS hs),by simp [hs]⟩

theorem isolated_iff {P S : Finset α} (hS : S⊆P)
    (A : meet P S) : Isolated (graph _ meet_nonempty) A ↔ S⊆A.val := by
  constructor
  · intro hh
    by_contra hn
    obtain ⟨s,hs,hsa⟩ := not_subset.mp hn
    exact hh ⟨{s},meet_single hS hs⟩ (by simp [graph,hsa])
  · intro h B
    change ¬Disjoint A.val B.val
    intro hdis
    exact (mem_meet.mp B.prop).2 (hdis.symm.mono_right h)

theorem noniso_reachable {P S : Finset α} (hS : S⊆P)
    {A B : meet P S} (ha : ¬Isolated (graph _ meet_nonempty) A)
    (hb : ¬Isolated (graph _ meet_nonempty) B) :
    (graph _ meet_nonempty).Reachable A B := by
  rw [isolated_iff hS] at ha hb
  obtain ⟨a,haS,haA⟩ := not_subset.mp ha
  obtain ⟨b,hbS,hbB⟩ := not_subset.mp hb
  let a' : meet P S := ⟨{a},meet_single hS haS⟩
  let b' : meet P S := ⟨{b},meet_single hS hbS⟩
  have h1 : (graph _ meet_nonempty).Adj A a' := by simp [graph,a',haA]
  have h2 : (graph _ meet_nonempty).Adj B b' := by simp [graph,b',hbB]
  by_cases he : a=b
  · have he' : a'=b' := Subtype.ext (by simp [a',b',he])
    exact h1.reachable.trans (by simpa only [← he'] using h2.reachable.symm)
  · have hab : (graph _ meet_nonempty).Adj a' b' := by simp [graph,a',b',he]
    exact h1.reachable.trans (hab.reachable.trans h2.reachable.symm)

theorem noniso_comp_le_one {P S : Finset α} (hS : S⊆P) :
    (nonisoComp (graph (meet P S) meet_nonempty)).ncard≤1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro c hc d hd
  obtain ⟨a,ha,hna⟩ := hc
  obtain ⟨b,hb,hnb⟩ := hd
  exact ha.symm.trans ((ConnectedComponent.eq.mpr (noniso_reachable hS hna hnb)).trans hb)

#print axioms meet_nonempty
#print axioms meet_single
#print axioms isolated_iff
#print axioms noniso_reachable
#print axioms noniso_comp_le_one
end
end TypeGraph
