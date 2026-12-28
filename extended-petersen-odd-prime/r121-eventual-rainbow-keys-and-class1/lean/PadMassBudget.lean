/- SPDX-License-Identifier: MIT -/
import RationalPadding

namespace PadMassBudget
open Finset HadwigerLean RationalMultiedges RationalPadding

variable {V E : Type*} [DecidableEq V]

/-- Weighted incidence double counting for finite indexed hypergraphs. -/
theorem weighted_incidence_sum (H : IndexedHypergraph V E) (w : E→ℚ) :
    ∑ v∈H.vertices,weightedDegree H w v=
      ∑ e∈H.edges,((H.edge e).card:ℚ)*w e := by
  classical
  unfold weightedDegree
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have heq : H.vertices.filter (fun v=>v∈H.edge e)=H.edge e := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨H.edge_subset e he h,h⟩⟩
  rw [←sum_filter,heq,sum_const,nsmul_eq_mul]

theorem total_weight_le_vertices (H : IndexedHypergraph V E) (w : E→ℚ)
    (hw : ∀ e∈H.edges,0≤w e) (hcard : ∀ e∈H.edges,1≤(H.edge e).card)
    (hdeg : ∀ v∈H.vertices,weightedDegree H w v=1) :
    ∑ e∈H.edges,w e≤H.vertices.card := by
  have hsum:=weighted_incidence_sum H w
  have hD : ∑ v∈H.vertices,weightedDegree H w v=(H.vertices.card:ℚ) := by
    calc
      _ = ∑ _v∈H.vertices,(1:ℚ) := sum_congr rfl (fun v hv=>hdeg v hv)
      _ = _ := by simp
  rw [hD] at hsum
  calc
    _ ≤ ∑ e∈H.edges,((H.edge e).card:ℚ)*w e := by
      apply sum_le_sum
      intro e he
      have h1 : (1:ℚ)≤(H.edge e).card := by exact_mod_cast hcard e he
      nlinarith [mul_le_mul_of_nonneg_right h1 (hw e he)]
    _ = _ := hsum.symm

/-- Missing slots to pad every edge to rank nine cost at most nine times
the number of original vertices when the original load is exactly one. -/
theorem padMass_le_vertices (H : IndexedHypergraph V E) (w : E→ℚ)
    (hw : ∀ e∈H.edges,0≤w e) (hcard : ∀ e∈H.edges,1≤(H.edge e).card)
    (hdeg : ∀ v∈H.vertices,weightedDegree H w v=1) :
    padMass H w≤9*(H.vertices.card:ℚ) := by
  unfold padMass
  calc
    _ ≤ ∑ e∈H.edges,w e*9 := by
      apply sum_le_sum
      intro e he
      have h1 : ((9-(H.edge e).card:ℕ):ℚ)≤9 := by exact_mod_cast Nat.sub_le 9 (H.edge e).card
      exact mul_le_mul_of_nonneg_left h1 (hw e he)
    _ = (∑ e∈H.edges,w e)*9 := (sum_mul _ _ _).symm
    _ ≤ _ := by
      have h:=total_weight_le_vertices H w hw hcard hdeg
      linarith

#print axioms weighted_incidence_sum
#print axioms total_weight_le_vertices
#print axioms padMass_le_vertices
end PadMassBudget
