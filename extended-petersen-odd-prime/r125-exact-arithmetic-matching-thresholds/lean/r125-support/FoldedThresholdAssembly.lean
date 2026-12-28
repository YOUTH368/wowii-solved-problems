/- SPDX-License-Identifier: MIT -/
import HostBarrierBounds
import OddReserveThreshold
namespace FoldedThresholdAssembly
open Finset SimpleGraph PrimeSupportCounts FoldedHost FoldedHostCounts HostBarrierBounds
open TutteBarrier UniversalThreshold OddReserveThreshold
noncomputable section

/-- Finite support maximization input. The actual graph part below is
unconditional once this numerical and equality characterization is proved. -/
def Extremal (P : Finset ℕ) (L : ℕ) : Prop :=
  (∀ T : Finset (Finset ℕ), (∀ A∈T,A⊆P ∧ A.Nonempty) → coeff P T≤L) ∧
  (∀ T : Finset (Finset ℕ), (∀ A∈T,A⊆P ∧ A.Nonempty) → coeff P T=L →
    ∃ S⊆P,S.Nonempty ∧ T=TypeGraph.meet P S) ∧
  (∃ S⊆P,S.Nonempty ∧ coeff P (TypeGraph.meet P S)=L)

theorem exact_max {P : Finset ℕ} {m L : ℕ} (hp : ∀ p∈P,p.Prime)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hm' : 2^P.card+1 ≤ m)
    (hExt : Extremal P L) :
    (∀ W⊆nonunits P m, barrier (graph P m) W≤2*(m*L/4)) ∧
    ∃ W⊆nonunits P m, barrier (graph P m) W=2*(m*L/4) := by
  obtain ⟨hCoeff,hTop,S,hS,hs,hmax⟩ := hExt
  have hTS : ∀ A∈TypeGraph.meet P S,A⊆P ∧ A.Nonempty :=
    fun A h => ⟨(TypeGraph.mem_meet.mp h).1,TypeGraph.meet_nonempty A h⟩
  have heL : Even L := hmax ▸ coeff_even (TypeGraph.meet P S) hp hTS ho hm
  have hub : ∀ W⊆nonunits P m, barrier (graph P m) W≤2*(m*L/4) := by
    intro W hW
    have hT := active_subsets hW
    have hc := hCoeff (active W) hT
    have hec := coeff_even (active W) hp hT ho hm
    have hed := barrier_even (graph P m) W
    by_cases h : coeff P (active W)=L
    · obtain ⟨S',hS',hs',he⟩ := hTop (active W) hT h
      have hup := barrier_top_upper W hW hp ho hm hS' hs' he
      rw [h] at hup
      obtain ⟨d,hd⟩ := hed
      omega
    · obtain ⟨a,ha⟩ := hec
      obtain ⟨b,hb⟩ := heL
      have hab : a+1≤b := by omega
      have hmul := Nat.mul_le_mul_left m hab
      rw [Nat.mul_add,Nat.mul_one] at hmul
      have hma : m*coeff P (active W)=2*(m*a) := by rw [ha,Nat.mul_add]; omega
      have hmb : m*L=2*(m*b) := by rw [hb,Nat.mul_add]; omega
      have hup := barrier_coarse W hW hp ho hm
      omega
  refine ⟨hub,?_⟩
  obtain ⟨W,hW,he,hlo⟩ := barrier_top_attained hp ho hm hS hs
  obtain ⟨a,ha⟩ := barrier_even (graph P m) W
  have h := hub W hW
  rw [he,hmax] at hlo
  exact ⟨W,hW,by omega⟩

theorem card_host {P : Finset ℕ} {m : ℕ} :
    Nat.card (V P m) = prodP P*m/2 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [vertices,Nat.card_Icc]

theorem universal_even_exact {P : Finset ℕ} {m L K : ℕ} (hp : ∀ p∈P,p.Prime)
    (hPn : P.Nonempty) (ho : Odd (prodP P*m)) (hm : 3 ≤ m)
    (hm' : 2^P.card+1 ≤ m) (hExt : Extremal P L)
    (hK : Even K) (hK0 : 0<K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      ∃ M : ((graph P m).induce X).Subgraph, M.IsPerfectMatching) ↔
      2*(m*L/4)≤K := by
  obtain ⟨x,hx⟩ := fiber_nonempty hp (show P⊆P from fun _ h=>h) ho hm
  have hj : typ x=P := hx
  have hxB : x∈nonunits P m := by change (typ x).Nonempty; rwa [hj]
  obtain ⟨hu,ha⟩ := exact_max hp ho hm hm' hExt
  apply universal_even (graph P m) (nonunits P m) _ K (fun _ => unit_universal) hxB
    (isolated_full hj) hu ha hK hK0
  rwa [card_host]

theorem universal_odd_exact {P : Finset ℕ} {m L K : ℕ} (hp : ∀ p∈P,p.Prime)
    (hPn : P.Nonempty) (ho : Odd (prodP P*m)) (hm : 3 ≤ m)
    (hm' : 2^P.card+1 ≤ m) (hExt : Extremal P L)
    (hK : Odd K) (hKN : K≤prodP P*m/2) :
    (∀ X : Set (V P m), X.ncard=K →
      ∃ u∈X,u∉nonunits P m ∧
        ∃ M : ((graph P m).induce (X\{u})).Subgraph,M.IsPerfectMatching) ↔
      2*(m*L/4)≤K-1 := by
  obtain ⟨x,hx⟩ := fiber_nonempty hp (show P⊆P from fun _ h=>h) ho hm
  have hj : typ x=P := hx
  have hxB : x∈nonunits P m := by change (typ x).Nonempty; rwa [hj]
  obtain ⟨hu,ha⟩ := exact_max hp ho hm hm' hExt
  apply universal_odd (graph P m) (nonunits P m) _ K (fun _ => unit_universal) hxB
    (isolated_full hj) hu ha hK
  rwa [card_host]

#print axioms exact_max
#print axioms card_host
#print axioms universal_even_exact
#print axioms universal_odd_exact
end
end FoldedThresholdAssembly
