/- SPDX-License-Identifier: MIT -/
import Problem14OrderLift

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V : Type}

theorem defectA_zero (b : Nat) : defect false 0 b=0 := by simp [defect]

/-- A single isolated or degree-one vertex can always be appended to
an actual Type-A order of the remaining graph. -/
theorem isolated_or_leaf_lift (A : V→V→Bool) (vs keep : List V) (v : V)
    (hp : vs.Perm (keep++[v])) (hd : degree A keep v≤1)
    (h : TypeA A keep) : TypeA A vs := by
  obtain ⟨w,hw,hcost⟩ := h
  have hdeg : degree A w v=degree A keep v := (hw.countP_eq (A v)).symm
  refine ⟨w++[v],hp.trans (hw.append_right [v]),?_⟩
  rw [rawCostA_append,hcost,List.nil_append]
  simp only [rawCost,Nat.add_zero,Nat.zero_add]
  change defect false (degree A w v) 0=0
  rw [hdeg]
  by_cases hz : degree A keep v=0
  · rw [hz]; exact defectA_zero _
  · exact defectA_odd _ _ (by omega)

/-- Removing an isolated vertex preserves all degree counts in the
remaining graph and hence preserves the Problem 14 hypothesis. -/
theorem isolate_safe (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep : List V) (v : V) (hp : vs.Perm (keep++[v]))
    (hi : ∀ u∈keep,A v u=false)
    (he : IndependentEven A vs) : IndependentEven A keep := by
  have hsub : keep⊆vs := fun _ hu=>hp.mem_iff.mpr (List.mem_append_left [v] hu)
  have hd (u : V) (hu : u∈keep) : degree A vs u=degree A keep u := by
    rw [degree_split A vs keep [v] hp u]
    have h : A u v=false := (sym u v).trans (hi u hu)
    simp [degree,h]
  intro u hu w hw hdu hdw
  exact he u (hsub hu) w (hsub hw)
    (by rw [hd u hu]; exact hdu)
    (by rw [hd w hw]; exact hdw)

/-- A leaf attached to an originally even-degree vertex safely
preserves the hypothesis after deletion. -/
theorem leaf_even_neighbor_safe (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep : List V) (v n : V) (hp : vs.Perm (keep++[v]))
    (hn : n∈keep) (hv : ∀ u∈keep,A v u=true ↔ u=n)
    (hneven : degree A vs n%2=0)
    (he : IndependentEven A vs) : IndependentEven A keep := by
  have hsub : keep⊆vs := fun _ hu=>hp.mem_iff.mpr (List.mem_append_left [v] hu)
  have hd_ne (u : V) (hu : u∈keep) (hu' : u≠n) : degree A vs u=degree A keep u := by
    rw [degree_split A vs keep [v] hp u]
    have h : A u v=false := by
      cases ha : A v u with
      | false=>exact (sym u v).trans ha
      | true=>exact False.elim (hu' ((hv u hu).mp ha))
    simp [degree,h]
  have hd_n : degree A vs n=degree A keep n+1 := by
    rw [degree_split A vs keep [v] hp n]
    have ha := (sym n v).trans ((hv n hn).mpr rfl)
    simp [degree,ha]
  have hodd : degree A keep n%2=1 := by omega
  intro u hu w hw hdu hdw
  have hu' : u≠n := fun h=>by subst u;omega
  have hw' : w≠n := fun h=>by subst w;omega
  exact he u (hsub hu) w (hsub hw)
    (by rw [hd_ne u hu hu'];exact hdu)
    (by rw [hd_ne w hw hw'];exact hdw)

/-- For two same-side odd vertices with identical rows on the opposite
side, deleting both loses an even number of neighbors at every vertex.
This includes paired leaf neighbors but is more general. -/
theorem twin_odd_pair_safe (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep : List V) (u v : V) (side : V→Bool) (b : Bool)
    (hp : vs.Perm (keep++[u,v])) (hb : BipartiteBy A vs side)
    (he : IndependentEven A vs)
    (hu : side u=b ∧ degree A vs u%2=1)
    (hv : side v=b ∧ degree A vs v%2=1)
    (ht : ∀ w∈vs,side w≠b → A w u=A w v) :
    IndependentEven A keep := by
  have hr : ∀ x∈[u,v],side x=b ∧ degree A vs x%2=1 := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hu
    · exact hv
  apply (safe_block_iff A sym vs keep [u,v] side b hp hb he hr).mpr
  intro w hw hside _ _
  have ht' := ht w hw hside
  cases h : A w u <;> simp [degree,h,←ht']

theorem twin_odd_pair_counterexample (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep : List V) (u v : V) (side : V→Bool) (b : Bool)
    (hp : vs.Perm (keep++[u,v])) (hb : BipartiteBy A vs side)
    (he : IndependentEven A vs)
    (hu : side u=b ∧ degree A vs u%2=1)
    (hv : side v=b ∧ degree A vs v%2=1)
    (ht : ∀ w∈vs,side w≠b → A w u=A w v)
    (hnot : ¬TypeA A vs) : IndependentEven A keep ∧ ¬TypeA A keep := by
  have hr : ∀ x∈[u,v],side x=b ∧ degree A vs x%2=1 := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact hu
    · exact hv
  exact ⟨twin_odd_pair_safe A sym vs keep u v side b hp hb he hu hv ht,
    fun h=>hnot (odd_block_lift A vs keep [u,v] side b hb hp hr h)⟩

#print axioms isolated_or_leaf_lift
#print axioms isolate_safe
#print axioms leaf_even_neighbor_safe
#print axioms twin_odd_pair_safe
#print axioms twin_odd_pair_counterexample
end Problem14
