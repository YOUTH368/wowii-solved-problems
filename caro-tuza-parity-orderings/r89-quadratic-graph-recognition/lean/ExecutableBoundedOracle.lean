/- SPDX-License-Identifier: MIT -/
import ExecutableAnchorPaths
import BoundedComponentOracle

namespace GraphDeletionBridge
open NeighborhoodObstruction LinearTwinAnchors CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

/-- Shrink a bad connected component by extracting a long shortest path,
or joining the linear-sized deterministic anchor set by short paths. -/
def shrinkConnected (A : V→V→Bool) (C : List V) (t : Nat) : List V :=
  if t=0 then C.take 1 else
    match longPrefix A C t with
    | some W=>W
    | none=>
      let R := (repsOf A C).take (t+1)
      match anchorExec A C R R with
      | []=>[]
      | s::as=>connectExec A C s (t+1) as

theorem shrinkConnected_correct (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (C : List V) (t : Nat) (hc : Connected A C) (hbad : t<(repsOf A C).length) :
    BadConnected A t C (shrinkConnected A C t) ∧
      (shrinkConnected A C t).length≤obstructionBound t := by
  obtain ⟨hRsub,hRn,hRsep,_⟩ := repsOf_correct A C
  unfold shrinkConnected
  split
  · rename_i ht
    subst t
    cases C with
    | nil =>
      cases he : repsOf A ([] : List V) with
      | nil => simp [he] at hbad
      | cons x xs =>
        have hh := hRsub (by rw [he];exact List.mem_cons_self)
        contradiction
    | cons r rest =>
      change BadConnected A 0 (r::rest) [r] ∧ 1≤obstructionBound 0
      refine ⟨⟨by intro x hx; simp at hx; subst x; exact List.mem_cons_self,?_,[r],by simp,
        List.Subset.refl _,?_,by simp⟩,by simp [obstructionBound]⟩
      · intro u hu v hv
        simp at hu hv
        subst u;subst v
        exact ⟨[],.nil r (by simp)⟩
      · intro u hu v hv hne
        simp at hu hv
        exact False.elim (hne (hu.trans hv.symm))
  · rename_i ht
    cases he : longPrefix A C t with
    | some W =>
      obtain ⟨hsub,hconn,hn,hsep,hl⟩ := longPrefix_some A sym C t (by omega) W he
      exact ⟨⟨hsub,hconn,W,hn,List.Subset.refl _,hsep,by omega⟩,by rw [hl];exact Nat.le_max_left _ _⟩
    | none =>
      let R := (repsOf A C).take (t+1)
      have hR : R⊆repsOf A C := List.take_subset _ _
      have hRN : R.Nodup := (List.take_sublist _ _).nodup hRn
      have hRL : R.length=t+1 := by simp [R,Nat.min_eq_left (by omega : t+1≤(repsOf A C).length)]
      have hRC : R⊆C := fun _ h=>hRsub (hR h)
      have hRS : Separated A C R := fun u hu v hv hne=>hRsep u (hR hu) v (hR hv) hne
      obtain ⟨hRU,hUC,hSU,hUL⟩ := anchorExec_quadratic A sym C R t hRL hRN hRC hRS
      have hshort := longPrefix_none A C t hc he
      dsimp only
      change BadConnected A t C (match anchorExec A C R R with | []=>[] | s::as=>connectExec A C s (t+1) as) ∧
        (match anchorExec A C R R with | []=>[] | s::as=>connectExec A C s (t+1) as).length≤obstructionBound t
      cases hU : anchorExec A C R R with
      | nil =>
        exfalso
        have hRempty : R=[] := by
          cases hr : R with
          | nil => rfl
          | cons r rs =>
            have hm := hRU (show r∈R by rw [hr];exact List.mem_cons_self)
            rw [hU] at hm;contradiction
        simp [hRempty] at hRL
      | cons s as =>
        have hsC := hUC (show s∈anchorExec A C R R by rw [hU];exact List.mem_cons_self)
        obtain ⟨hsW,hAW,hWC,hWL,hReach⟩ := connectExec_correct A C as s (t+1) hsC
          (fun v hv=>hshort s hsC v (hUC (hU.symm ▸ List.mem_cons_of_mem _ hv)))
        let W := connectExec A C s (t+1) as
        have hUW : anchorExec A C R R⊆W := by
          intro v hv
          rw [hU] at hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hsW
          · exact hAW hv
        have hR' : R⊆W := fun _ hv=>hUW (hRU hv)
        have hsep' := separated_mono A hUW hSU
        have hconn := connected_from_root A W s sym hReach
        rw [hU,List.length_cons] at hUL
        have hm : as.length≤2*t := by omega
        refine ⟨⟨hWC,hconn,R,hRN,hR',hsep',by omega⟩,?_⟩
        exact Nat.le_trans hWL (Nat.le_trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right (t+1) hm) 1) (Nat.le_max_right _ _))

/-- Actual bounded obstruction finder from raw finite graph adjacency.
It uses component expansion, deterministic representatives, shortest
path extraction and actual anchor paths, not all-subset enumeration. -/
def fastBoundedOracle (A : V→V→Bool) (t : Nat) (vs : List V) : Option (List V) :=
  (wholeComponentOracle A t vs).map (fun C=>shrinkConnected A C t)

theorem fastBoundedOracle_some (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs W : List V) (h : fastBoundedOracle A t vs=some W) :
    BadConnected A t vs W ∧ W.length≤obstructionBound t := by
  unfold fastBoundedOracle at h
  cases he : wholeComponentOracle A t vs with
  | none=>simp [he] at h
  | some C=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst W
    obtain ⟨hCV,hconn,R,hn,hRC,hsep,hlen⟩ := wholeComponentOracle_some A sym t vs C he
    have hbad : t<(repsOf A C).length := by
      by_cases hl : (repsOf A C).length≤t
      · have hR := (repsOf_threshold A sym C t).mp hl R hn hRC hsep
        omega
      · omega
    obtain ⟨hB,hL⟩ := shrinkConnected_correct A sym C t hconn hbad
    exact ⟨bad_connected_mono A t C vs _ hB (fun _ hv=>hCV (hB.1 hv)),hL⟩

theorem fastBoundedOracle_none (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs : List V) : fastBoundedOracle A t vs=none ↔ Good A t vs := by
  rw [←wholeComponentOracle_none A sym t vs]
  unfold fastBoundedOracle
  cases wholeComponentOracle A t vs <;> simp

theorem fastBoundedOracle_valid (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) : OracleValid (Good A t) (fastBoundedOracle A t) :=
  graph_oracle_valid A t _ (fastBoundedOracle_none A sym t)
    (fun vs W h=>(fastBoundedOracle_some A sym t vs W h).1)

theorem fastBoundedOracle_tree (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) :
    treeNodes (fastBoundedOracle A t) k vs≤(k+1)*(obstructionBound t)^k :=
  treeNodes_bound _ _ (by unfold obstructionBound;omega)
    (fun vs W h=>(fastBoundedOracle_some A sym t vs W h).2) k vs

theorem fastBounded_search_correct (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs ds : List V) (h : search (fastBoundedOracle A t) k vs=some ds) :
    ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧ GoodComponents A t (survivors vs ds) := by
  obtain ⟨hn,hs,hl,hg⟩ := search_sound (Good A t) _ (fastBoundedOracle_valid A sym t)
    k vs ds h
  exact ⟨hn,hs,hl,(good_iff_components A sym t _).mp hg⟩

theorem fastBounded_search_failure_iff (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) :
    search (fastBoundedOracle A t) k vs=none ↔
      ¬ ∃ ds : List V,ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧ GoodComponents A t (survivors vs ds) :=
  graph_search_failure_iff A sym t k vs _ (fastBoundedOracle_none A sym t)
    (fun vs W h=>(fastBoundedOracle_some A sym t vs W h).1)

#print axioms shrinkConnected_correct
#print axioms fastBoundedOracle_some
#print axioms fastBoundedOracle_none
#print axioms fastBoundedOracle_valid
#print axioms fastBoundedOracle_tree
#print axioms fastBounded_search_correct
#print axioms fastBounded_search_failure_iff
end GraphDeletionBridge
