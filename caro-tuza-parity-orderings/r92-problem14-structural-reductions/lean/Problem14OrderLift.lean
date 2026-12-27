/- SPDX-License-Identifier: MIT -/
import Problem14SafeBlock

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V : Type}

theorem defectA_odd (a b : Nat) (h : a%2=1) : defect false a b=0 := by
  simp [defect,show a%2≠0 by omega]

theorem defectA_indep_later (a b c : Nat) : defect false a b=defect false a c := by
  simp [defect]

theorem rawCostA_append (A : V→V→Bool) (before w more : List V) :
    rawCost A false before (w++more) =
      rawCost A false before w + rawCost A false (before++w) more := by
  induction w generalizing before with
  | nil=>simp [rawCost]
  | cons v w ih=>
    simp only [List.cons_append,rawCost]
    rw [ih (before++[v]),defectA_indep_later _ ((w++more).countP (A v)) (w.countP (A v))]
    simp [List.append_assoc,Nat.add_assoc]

theorem append_block_cost_zero (A : V→V→Bool) (vs before removed : List V)
    (side : V→Bool) (b : Bool) (hb : BipartiteBy A vs side)
    (hp : vs.Perm (before++removed))
    (hr : ∀ v∈removed,side v=b ∧ degree A vs v%2=1) :
    rawCost A false before removed=0 := by
  induction removed generalizing before with
  | nil=>rfl
  | cons v rs ih=>
    have hv := hr v List.mem_cons_self
    have hm : v∈vs := hp.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
    have h := same_side_degree A vs before (v::rs) side b hb hp
      (fun u hu=>(hr u hu).1) v hm hv.1
    have ho : before.countP (A v)%2=1 := by
      change degree A before v%2=1
      rw [←h]
      exact hv.2
    have hp' : vs.Perm ((before++[v])++rs) := by simpa [List.append_assoc] using hp
    have hi := ih (before++[v]) hp' (fun u hu=>hr u (List.mem_cons_of_mem _ hu))
    simp only [rawCost,defectA_odd _ _ ho,hi,Nat.add_zero]

/-- An independently certified legal deletion block, in reverse
elimination order, lifts an actual Type-A permutation of the survivor. -/
theorem odd_block_lift (A : V→V→Bool) (vs keep removed : List V)
    (side : V→Bool) (b : Bool) (hb : BipartiteBy A vs side)
    (hp : vs.Perm (keep++removed))
    (hr : ∀ v∈removed,side v=b ∧ degree A vs v%2=1)
    (h : TypeA A keep) : TypeA A vs := by
  obtain ⟨w,hw,hcost⟩ := h
  have hperm : vs.Perm (w++removed) := hp.trans (hw.append_right removed)
  refine ⟨w++removed,hperm,?_⟩
  have hz := append_block_cost_zero A vs w removed side b hb hperm hr
  rw [rawCostA_append,hcost,List.nil_append,hz]

/-- If the exact safe condition holds, a smaller counterexample
must remain. Thus all nonempty safe blocks are impossible in a
minimum-order counterexample to Problem 14. -/
theorem safe_block_counterexample (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (vs keep removed : List V) (side : V→Bool) (b : Bool)
    (hp : vs.Perm (keep++removed)) (hb : BipartiteBy A vs side)
    (he : IndependentEven A vs)
    (hr : ∀ u∈removed,side u=b ∧ degree A vs u%2=1)
    (hnot : ¬ TypeA A vs) (hn : removed≠[])
    (hsafe : ∀ v∈vs,side v≠b → degree A vs v%2=1 →
        (∃ u∈vs,side u=b ∧ degree A vs u%2=0 ∧ A u v=true) →
        degree A removed v%2=0) :
    BipartiteBy A keep side ∧ IndependentEven A keep ∧
      keep.length<vs.length ∧ ¬ TypeA A keep := by
  have hsub : keep⊆vs := fun _ hu=>hp.mem_iff.mpr (List.mem_append_left _ hu)
  refine ⟨fun u hu v hv h=>hb u (hsub hu) v (hsub hv) h,
    (safe_block_iff A sym vs keep removed side b hp hb he hr).mpr hsafe,?_,?_⟩
  · have h := hp.length_eq
    rw [List.length_append] at h
    cases removed <;> simp_all <;> omega
  · exact fun h=>hnot (odd_block_lift A vs keep removed side b hb hp hr h)

#print axioms defectA_odd
#print axioms rawCostA_append
#print axioms append_block_cost_zero
#print axioms odd_block_lift
#print axioms safe_block_counterexample
end Problem14
