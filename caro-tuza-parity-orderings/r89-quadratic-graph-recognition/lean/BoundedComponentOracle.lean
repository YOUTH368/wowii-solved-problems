/- SPDX-License-Identifier: MIT -/
import ComponentOracle
import ConnectedObstruction
import BoundedSearchTree

namespace GraphDeletionBridge
open NeighborhoodObstruction LinearTwinAnchors CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

omit [BEq V] [LawfulBEq V] in
theorem bad_smaller (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs W : List V) (h : BadConnected A t vs W) :
    ∃ U,BadConnected A t vs U ∧ U.length≤obstructionBound t := by
  obtain ⟨hWV,hconn,reps,hn,hs,hsep,hlen⟩ := h
  by_cases ht : t=0
  · subst t
    cases reps with
    | nil => simp at hlen
    | cons r rs =>
      refine ⟨[r],⟨?_,?_,[r],by simp,List.Subset.refl _,?_,by simp⟩,by simp [obstructionBound]⟩
      · intro v hv; simp at hv; subst v; exact hWV (hs List.mem_cons_self)
      · intro u hu v hv
        simp at hu hv
        subst u;subst v
        exact ⟨[],.nil r (by simp)⟩
      · intro u hu v hv hne
        simp at hu hv
        exact False.elim (hne (hu.trans hv.symm))
  · let R := reps.take (t+1)
    have hR : R⊆reps := List.take_subset _ _
    have hRn : R.Nodup := (List.take_sublist _ _).nodup hn
    have hRLen : R.length=t+1 := by simp [R,Nat.min_eq_left (by omega : t+1≤reps.length)]
    have hRsep : Separated A W R := fun u hu v hv hne=>hsep u (hR hu) v (hR hv) hne
    obtain ⟨U,R',hUW,hconn',hRU,hnd,hL,hsep',hB⟩ :=
      NeighborhoodObstruction.quadratic_connected_obstruction A sym W hconn R t (by omega)
        hRLen hRn (fun _ hv=>hs (hR hv)) hRsep
    exact ⟨U,⟨fun _ hv=>hWV (hUW hv),hconn',R',hnd,hRU,hsep',hL⟩,hB⟩

def connectedB (A : V→V→Bool) (W : List V) : Bool :=
  W.all (fun r=>W.all (fun v=>(componentList A W r).contains v))

omit [DecidableEq V] in
theorem connectedB_iff (A : V→V→Bool) (W : List V) :
    connectedB A W=true ↔ Connected A W := by
  simp only [connectedB,List.all_eq_true,List.contains_iff_mem,componentList_mem]
  constructor
  · intro h u hu v hv
    exact h v hv u hu
  · intro h u hu v hv
    exact h v hv u hu

def badB (A : V→V→Bool) (t : Nat) (W : List V) : Bool :=
  connectedB A W && decide (t<(repsOf A W).length)

theorem badB_iff (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (W : List V) :
    badB A t W=true ↔ BadConnected A t W W := by
  rw [badB,Bool.and_eq_true,connectedB_iff,decide_eq_true_eq]
  obtain ⟨hs,hn,hsep,hcov⟩ := repsOf_correct A W
  constructor
  · rintro ⟨hc,hl⟩
    exact ⟨List.Subset.refl _,hc,_,hn,hs,hsep,hl⟩
  · rintro ⟨_,hc,reps,hrn,hR,hsep',hl⟩
    have he := separated_le_cover A sym W reps _ hrn hR hs hsep'
      (fun v hv=>hcov v (hR hv))
    exact ⟨hc,by omega⟩

def subsetLists : List V→List (List V)
  | [] => [[]]
  | x::xs => let ss:=subsetLists xs; ss++ss.map (x::·)

omit [BEq V] [LawfulBEq V] [DecidableEq V] in
theorem subsetLists_sublist (xs W : List V) (h : W∈subsetLists xs) : W.Sublist xs := by
  induction xs generalizing W with
  | nil =>
    simp [subsetLists] at h
    subst W; exact List.Sublist.refl _
  | cons x xs ih =>
    simp only [subsetLists,List.mem_append,List.mem_map] at h
    rcases h with h|⟨u,hu,rfl⟩
    · exact (ih _ h).cons _
    · exact (ih _ hu).cons_cons _

omit [BEq V] [LawfulBEq V] [DecidableEq V] in
theorem filter_mem_subsetLists (xs : List V) (p : V→Bool) :
    xs.filter p∈subsetLists xs := by
  induction xs with
  | nil => simp [subsetLists]
  | cons x xs ih =>
    cases h : p x
    · simp [subsetLists,h,ih]
    · simp [subsetLists,h,ih]

omit [DecidableEq V] in
theorem bad_filter_subset (A : V→V→Bool) (t : Nat) (vs U : List V)
    (h : BadConnected A t vs U) :
    let W := (dedup vs).filter (U.contains ·)
    W∈subsetLists (dedup vs) ∧ W.length≤U.length ∧ BadConnected A t vs W := by
  dsimp
  let W := (dedup vs).filter (U.contains ·)
  have hWU : W⊆U := fun _ hv=>List.contains_iff_mem.mp ((List.mem_filter.mp hv).2)
  have hUW : U⊆W := fun v hv=>List.mem_filter.mpr ⟨(dedup_mem vs v).mpr (h.1 hv),List.contains_iff_mem.mpr hv⟩
  have hN : W.Nodup := List.filter_sublist.nodup (dedup_nodup vs)
  obtain ⟨hu,hconn,R,hn,hR,hsep,hL⟩ := h
  exact ⟨filter_mem_subsetLists _ _,hN.length_le_of_subset hWU,
    (fun _ hv=>hu (hWU hv)),(fun u h_u v h_v=>by
      obtain ⟨xs,hp⟩ := hconn u (hWU h_u) v (hWU h_v)
      exact ⟨xs,hp.mono (fun _ hmem=>hUW hmem)⟩),
    R,hn,(fun _ hv=>hUW (hR hv)),separated_mono A hUW hsep,hL⟩

/-- Complete executable small-witness reference oracle. It enumerates
subsets, so its per-call implementation is not FPT. The certified
bounded search tree applies independently of oracle implementation. -/
def boundedOracle (A : V→V→Bool) (t : Nat) (vs : List V) : Option (List V) :=
  (subsetLists (dedup vs)).find? (fun W=>decide (W.length≤obstructionBound t) && badB A t W)

theorem boundedOracle_some (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs W : List V) (h : boundedOracle A t vs=some W) :
    BadConnected A t vs W ∧ W.length≤obstructionBound t := by
  have hAnd := List.find?_some h
  simp only [Bool.and_eq_true] at hAnd
  obtain ⟨hLen,hB⟩ := hAnd
  have hm := List.mem_of_find?_eq_some h
  have hs := (subsetLists_sublist _ _ hm).subset
  have hbad := (badB_iff A sym t W).mp hB
  exact ⟨bad_connected_mono A t W vs W hbad (fun v hv=>(dedup_mem vs v).mp (hs hv)),of_decide_eq_true hLen⟩

theorem boundedOracle_none (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs : List V) :
    boundedOracle A t vs=none ↔ Good A t vs := by
  constructor
  · rintro he ⟨U,hu⟩
    obtain ⟨W,hW,hB⟩ := bad_smaller A sym t vs U hu
    obtain ⟨hm,hlen,hbad⟩ := bad_filter_subset A t vs W hW
    have hnone := List.find?_eq_none.mp he _ hm
    apply hnone
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.le_trans hlen hB),
      (badB_iff A sym t _).mpr (bad_connected_mono A t vs _ _ hbad (List.Subset.refl _))⟩
  · intro hg
    cases he : boundedOracle A t vs with
    | none => rfl
    | some W => exact False.elim (hg ⟨W,(boundedOracle_some A sym t vs W he).1⟩)

theorem boundedOracle_valid (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) : OracleValid (Good A t) (boundedOracle A t) :=
  graph_oracle_valid A t _ (boundedOracle_none A sym t)
    (fun vs W h=>(boundedOracle_some A sym t vs W h).1)

theorem boundedOracle_tree (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) :
    treeNodes (boundedOracle A t) k vs≤(k+1)*(obstructionBound t)^k :=
  treeNodes_bound _ _ (by unfold obstructionBound; omega)
    (fun vs W h=>(boundedOracle_some A sym t vs W h).2) k vs

theorem boundedOracle_failure_iff (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) :
    search (boundedOracle A t) k vs=none ↔
      ¬ ∃ ds : List V,ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧
        GoodComponents A t (survivors vs ds) :=
  graph_search_failure_iff A sym t k vs _ (boundedOracle_none A sym t)
    (fun vs W h=>(boundedOracle_some A sym t vs W h).1)

#print axioms bad_smaller
#print axioms connectedB_iff
#print axioms badB_iff
#print axioms subsetLists_sublist
#print axioms filter_mem_subsetLists
#print axioms bad_filter_subset
#print axioms boundedOracle_some
#print axioms boundedOracle_none
#print axioms boundedOracle_valid
#print axioms boundedOracle_tree
#print axioms boundedOracle_failure_iff
end GraphDeletionBridge
