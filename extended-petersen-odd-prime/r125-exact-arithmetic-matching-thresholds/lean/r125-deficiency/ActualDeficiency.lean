/- SPDX-License-Identifier: MIT -/
import Deficiency
import FinalFoldedThreshold
namespace ActualDeficiency
open SimpleGraph Deficiency Finset FoldedHost PrimeSupportCounts
open FoldedThresholdAssembly FinalFoldedThreshold PrimeExtremal
noncomputable section

theorem matching_exists {V : Type*} (G : SimpleGraph V) :
    ∃ d : ℕ, ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard=d := by
  refine ⟨(⊥ : G.Subgraph).vertsᶜ.ncard,⊥,?_,rfl⟩
  intro v hv
  simp at hv

/-- Actual minimum number of unmatched vertices over graph matchings. -/
noncomputable def defect {V : Type*} (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (matching_exists G)

theorem defect_attained {V : Type*} (G : SimpleGraph V) :
    ∃ M : G.Subgraph,M.IsMatching ∧ M.vertsᶜ.ncard=defect G := by
  classical
  exact Nat.find_spec (matching_exists G)

theorem defect_min {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hm : M.IsMatching) : defect G≤M.vertsᶜ.ncard := by
  classical
  exact Nat.find_min' (matching_exists G) ⟨M,hm,rfl⟩

theorem worst_defect {V : Type*} [Finite V] (G : SimpleGraph V)
    (B : Set V) (D K : ℕ) (hunit : ∀ x∉B,G.IsUniversal x)
    (hupper : ∀ W⊆B,TutteBarrier.barrier G W≤D)
    (hatt : ∃ W⊆B,TutteBarrier.barrier G W=D)
    (hK : Even K) (hBK : B.ncard<K) (hKV : K≤Nat.card V) :
    (∀ X : Set V, X.ncard=K → defect (G.induce X)≤D-K) ∧
    (∃ X : Set V, X.ncard=K ∧ defect (G.induce X)=D-K) := by
  obtain ⟨hu,ha⟩ := worst_deficiency G B D K hunit hupper hatt hK hBK hKV
  have hh : ∀ X : Set V, X.ncard=K → defect (G.induce X)≤D-K := by
    intro X hX
    obtain ⟨M,hm,hd⟩ := hu X hX
    exact (defect_min hm).trans hd
  refine ⟨hh,?_⟩
  obtain ⟨X,hX,hM⟩ := ha
  obtain ⟨M,hm,hMdef⟩ := defect_attained (G.induce X)
  exact ⟨X,hX,le_antisymm (hh X hX) (hMdef ▸ hM M hm)⟩

theorem folded_worst_defect {P : Finset ℕ} {m K : ℕ}
    (hp : ∀ p∈P,p.Prime ∧ 3≤p) (hP : P.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hm' : 2^P.card+1 ≤ m)
    (hK : Even K) (hBK : (nonunits P m).ncard<K)
    (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      defect ((graph P m).induce X)≤2*(m*Lambda P hP/4)-K) ∧
    (∃ X : Set (V P m), X.ncard=K ∧
      defect ((graph P m).induce X)=2*(m*Lambda P hP/4)-K) := by
  obtain ⟨hu,ha⟩ := exact_barrier_actual hp hP ho hm hm'
  apply worst_defect (graph P m) (nonunits P m) _ K (fun _ => unit_universal)
    hu ha hK hBK
  rwa [card_host]

#print axioms defect_attained
#print axioms defect_min
#print axioms worst_defect
#print axioms folded_worst_defect
end
end ActualDeficiency
