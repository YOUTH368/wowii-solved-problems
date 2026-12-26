/- SPDX-License-Identifier: MIT -/
import HolePairing
set_option warningAsError true
namespace EPGHole
variable {V : Type*} [DecidableEq V]

def unord (xs : List (Edge V)) : List (Sym2 V) :=
  xs.map (fun e => s(e.1,e.2))

/-- Each unordered factor contains precisely as many incident edges as its
directed list count, assuming no repetitions after forgetting orientation. -/
theorem incidence_card_eq_degree (xs : List (Edge V)) (v : V)
    (hn : (unord xs).Nodup) :
    ((unord xs).toFinset.filter (fun e => v∈e)).card = deg xs v := by
  classical
  have h : ((unord xs).filter (fun e => decide (v∈e))).Nodup :=
    List.filter_sublist.nodup hn
  have ht := List.toFinset_card_of_nodup h
  rw [List.toFinset_filter] at ht
  have hdeg : deg xs v = ((unord xs).filter (fun e => decide (v∈e))).length := by
    rw [←List.countP_eq_length_filter]
    unfold unord deg
    rw [List.countP_map]
    apply List.countP_congr
    intro e _
    simp only [Function.comp_apply, decide_eq_true_eq, Sym2.mem_iff]
    exact or_congr eq_comm eq_comm
  rw [hdeg]
  simpa only [decide_eq_true_eq] using ht

/-- A genuine factorization of a simple graph's unordered edge set. Each
factor meets each vertex exactly once; distinct factors are disjoint; every
edge of G belongs to a factor and conversely. -/
def HasFactors (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ F : Fin r → Finset (Sym2 V),
    (∀ i v, ((F i).filter (fun e=>v∈e)).card=1) ∧
    (∀ i j, i≠j → Disjoint (F i) (F j)) ∧
    (∀ e : Sym2 V, e∈G.edgeSet ↔ ∃ i, e∈F i)

/-- Directed list factor certificates imply actual simple-graph
one-factorization (no false loops or reverse-edge duplicates). -/
theorem graph_factors_of_lists (G : SimpleGraph V) (ls : List (List (Edge V)))
    (hp : ∀ xs∈ls, Perfect xs)
    (hn : (ls.flatMap unord).Nodup)
    (hcover : ∀ e : Sym2 V, e∈ls.flatMap unord ↔ e∈G.edgeSet) :
    HasFactors G ls.length := by
  classical
  have h := List.nodup_flatMap.mp hn
  let F : Fin ls.length → Finset (Sym2 V) := fun i => (unord (ls.get i)).toFinset
  refine ⟨F,?_,?_,?_⟩
  · intro i v
    exact (incidence_card_eq_degree (ls.get i) v (h.1 _ (ls.get_mem i))).trans (hp _ (ls.get_mem i) v)
  · intro i j hij
    have hd : ∀ (i j : Fin ls.length), i<j → (unord (ls.get i)).Disjoint (unord (ls.get j)) :=
      List.pairwise_iff_get.mp h.2
    rcases lt_or_gt_of_ne hij with hi | hj
    · exact Finset.disjoint_left.mpr (fun a ha hb => List.disjoint_left.mp (hd i j hi) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
    · exact Disjoint.symm (Finset.disjoint_left.mpr (fun a ha hb => List.disjoint_left.mp (hd j i hj) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)))
  · intro e
    rw [←hcover,List.mem_flatMap]
    constructor
    · rintro ⟨xs,hxs,he⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hxs
      exact ⟨i,List.mem_toFinset.mpr he⟩
    · rintro ⟨i,hi⟩
      exact ⟨ls.get i,ls.get_mem i,List.mem_toFinset.mp hi⟩

#print axioms incidence_card_eq_degree
#print axioms graph_factors_of_lists
end EPGHole
