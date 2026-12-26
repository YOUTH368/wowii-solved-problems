/- SPDX-License-Identifier: MIT -/
import GraphFactors
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option warningAsError true
namespace EPGHole
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Proper edge coloring of the actual unordered edges; incident distinct
edges must have distinct colors. -/
def ProperEdgeColoring (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin r, ∀ (e f : G.edgeSet), e≠f →
    (∃ v : V, v ∈ (e:Sym2 V) ∧ v ∈ (f:Sym2 V)) → c e≠c f

/-- Exact chromatic index, phrased as existence at r and a lower bound on
every proper edge coloring; no computational search assumption. -/
def HasChromaticIndex (G : SimpleGraph V) (r : ℕ) : Prop :=
  ProperEdgeColoring G r ∧ ∀ s, ProperEdgeColoring G s → r ≤ s

/-- An actual one-factorization gives a proper edge coloring. -/
theorem hasFactors_properEdgeColoring {G : SimpleGraph V} {r : ℕ}
    (h : HasFactors G r) : ProperEdgeColoring G r := by
  classical
  obtain ⟨F,hF,hd,hcover⟩ := h
  choose c hc using (fun e : G.edgeSet => (hcover e.val).mp e.property)
  refine ⟨c,?_⟩
  intro e f hne ⟨v,he,hf⟩ heq
  have heF : e.val ∈ (F (c e)).filter (fun x => v∈x) := Finset.mem_filter.mpr ⟨hc e,he⟩
  have hfF : f.val ∈ (F (c e)).filter (fun x => v∈x) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨hc f,hf⟩
  have hcard : ((F (c e)).filter (fun x => v∈x)).card ≤ 1 := (hF _ _).le
  exact hne (Subtype.ext (Finset.card_le_one_iff.mp hcard heF hfF))

variable [Fintype V]

/-- Every vertex of an r-factorizable graph has degree exactly r. -/
theorem hasFactors_regular (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (h : HasFactors G r) : G.IsRegularOfDegree r := by
  classical
  obtain ⟨F,hF,hd,hcover⟩ := h
  intro v
  have hset : G.incidenceFinset v =
      (Finset.univ : Finset (Fin r)).biUnion (fun i => (F i).filter (fun e => v∈e)) := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset]
    change (e∈G.edgeSet ∧ v∈e) ↔ _
    rw [hcover e]
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨⟨i,hi⟩,hv⟩
      exact ⟨i,hi,hv⟩
    · rintro ⟨i,hi,hv⟩
      exact ⟨⟨i,hi⟩,hv⟩
  have hdis : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => (F i).filter (fun e => v∈e)) := by
    intro i _ j _ hij
    exact (hd i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [←G.card_incidenceFinset_eq_degree,hset,Finset.card_biUnion hdis]
  simp [hF]

/-- The colors on the incident edges at any vertex form an injection into
the color set, giving the universal degree lower bound. -/
theorem properEdgeColoring_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (h : ProperEdgeColoring G s) (v : V) : G.degree v ≤ s := by
  classical
  obtain ⟨c,hc⟩ := h
  let f : G.incidenceSet v → Fin s := fun e => c ⟨e.val,e.property.1⟩
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    have hEq : (⟨e.val,e.property.1⟩:G.edgeSet) = ⟨e'.val,e'.property.1⟩ := by
      by_contra hn
      exact hc _ _ hn ⟨v,e.property.2,e'.property.2⟩ he
    exact congrArg (fun x : G.edgeSet => x.val) hEq
  have hle := Fintype.card_le_of_injective f hf
  rw [G.card_incidenceSet_eq_degree v,Fintype.card_fin] at hle
  exact hle

/-- In a nonempty actual graph, an r-one-factorization proves chromatic index
exactly r, via proper coloring and the degree obstruction. -/
theorem hasFactors_chromaticIndex (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {r : ℕ} (h : HasFactors G r) : HasChromaticIndex G r := by
  refine ⟨hasFactors_properEdgeColoring h,?_⟩
  intro s hs
  obtain ⟨v⟩ := ‹Nonempty V›
  have hd := hasFactors_regular G h v
  rw [←hd]
  exact properEdgeColoring_lower G hs v

#print axioms hasFactors_properEdgeColoring
#print axioms hasFactors_regular
#print axioms properEdgeColoring_lower
#print axioms hasFactors_chromaticIndex
end EPGHole
