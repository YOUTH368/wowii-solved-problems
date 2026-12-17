import Order35Final

namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

def availableSlotWeight (p d k z : ℕ) : ℕ :=
  if 2≤z then guardedChoose (p-1) k 1
  else if z=1 then oneFixedNumerator p d k
  else nominalNumerator p d k

/-- No independence assumption on the role sets: each genuinely safe
fixed neighbor may be used, but the probabilistic credit is truncated at two. -/
theorem available_slot_marginal (P C L U : Finset V) (N D : V → Finset V)
    (w : V) (k d : ℕ) (hw : w∈P) (hPC : Disjoint P C)
    (hSub : ∀ v, D v⊆N v)
    (hLink : ∀ v c, c∈C → c∈D v → N c⊆insert v (N v))
    (hSelf : w∉D w) (hD : 1≤d ∧ d≤P.card-1 ∧ d≤(D w).card)
    (hU : U⊆D w) (hUP : Disjoint U P) :
    availableSlotWeight P.card d k U.card≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  have hTr : ((P.powersetCard k).filter (fun K => w∈omitMarked D K)).card≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
    apply omission_incidence_mono _ _ _ (fun K hK => ?_) w
    exact omitMarked_available_subset_always N D L C K
      (Finset.disjoint_left.mpr fun _ hk hc => (Finset.disjoint_left.mp hPC) ((mem_powersetCard.mp hK).1 hk) hc)
      hSub hLink
  apply le_trans ?_ hTr
  by_cases h2 : 2≤U.card
  · obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card_iff_nontrivial.mp h2
    rw [availableSlotWeight,if_pos h2]
    exact actual_degree_two_fixed P D w u v k hw (hU hu) (hU hv) hne
      (fun h => (Finset.disjoint_left.mp hUP) hu h) (fun h => (Finset.disjoint_left.mp hUP) hv h)
  · by_cases h1 : U.card=1
    · obtain ⟨u,hu⟩ := card_eq_one.mp h1
      have hU' : u∈U := hu.symm ▸ mem_singleton_self _
      rw [availableSlotWeight,if_neg h2,if_pos h1]
      exact actual_degree_one_fixed P D w u d k hw hSelf (hU hU')
        (fun h => (Finset.disjoint_left.mp hUP) hU' h) hD.1 hD.2.2 (by omega)
    · rw [availableSlotWeight,if_neg h2,if_neg h1]
      exact actual_degree_baseline P D w d k hw hSelf hD.2.2 hD.2.1

/-- Turn per-vertex affine lower certificates and signed role count
bounds into a single integral lower score. Roles need not be disjoint. -/
theorem affine_score_sum {ι : Type*} [Fintype ι] (P : Finset V)
    (roles : ι → Finset V) (price goal : ι → ℤ) (base : V → ℤ) (score : V → ℕ)
    (hR : ∀ i, roles i⊆P)
    (hCount : ∀ i, goal i≤((roles i).card : ℤ)*price i)
    (hFloor : ∀ w∈P, base w+(∑ i, if w∈roles i then price i else 0)≤(score w : ℤ)) :
    (∑ w ∈ P,base w)+(∑ i, goal i)≤(↑(∑ w∈P,score w) : ℤ) := by
  classical
  have h := sum_le_sum hFloor
  rw [sum_add_distrib,Finset.sum_comm] at h
  have hS (i : ι) :
      (∑ w∈P,if w∈roles i then price i else 0)=((roles i).card : ℤ)*price i := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hR i)]
    simp
  have hInt : (↑(∑ w∈P,score w) : ℤ) = ∑ w∈P,(score w : ℤ) := by push_cast; rfl
  rw [hInt]
  exact (add_le_add_right (sum_le_sum (fun i _ => (hCount i).trans_eq (hS i).symm)) _).trans h

#print axioms available_slot_marginal
#print axioms affine_score_sum
end Wowii384b.Marking
