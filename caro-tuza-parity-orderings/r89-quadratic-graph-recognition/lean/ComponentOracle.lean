/- SPDX-License-Identifier: MIT -/
import FiniteComponentSearch
import TwinRepresentatives

namespace GraphDeletionBridge
open NeighborhoodObstruction LinearTwinAnchors CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

def dedup : List V→List V
  | [] => []
  | x::xs =>
    let ys := dedup xs
    if ys.contains x then ys else x::ys

omit [DecidableEq V] in
theorem dedup_mem (xs : List V) (u : V) : u∈dedup xs ↔ u∈xs := by
  induction xs generalizing u with
  | nil => simp [dedup]
  | cons x xs ih =>
    unfold dedup
    cases h : (dedup xs).contains x
    · simp only [h,Bool.false_eq_true,if_false,List.mem_cons,ih u]
    · have hx := (List.contains_iff_mem.mp h)
      simp only [h,if_true,List.mem_cons,ih u]
      exact ⟨Or.inr,fun he=>he.elim (fun hu=>hu ▸ (ih x).mp hx) id⟩

omit [DecidableEq V] in
theorem dedup_nodup (xs : List V) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    unfold dedup
    cases h : (dedup xs).contains x
    · simp only [h,Bool.false_eq_true,if_false,List.nodup_cons]
      exact ⟨fun hx=>Bool.false_ne_true (h.symm.trans (List.contains_iff_mem.mpr hx)),ih⟩
    · simpa only [h,if_true] using ih

def repsOf (A : V→V→Bool) (C : List V) : List V := repExec A C (dedup C)

theorem repsOf_correct (A : V→V→Bool) (C : List V) :
    repsOf A C⊆C ∧ (repsOf A C).Nodup ∧ Separated A C (repsOf A C) ∧
    RepCover A C C (repsOf A C) := by
  obtain ⟨hsub,hn,hs,hc⟩ := repExec_correct A C (dedup C) (dedup_nodup C)
  exact ⟨fun v hv=>(dedup_mem C v).mp (hsub hv),hn,hs,
    fun v hv=>hc v ((dedup_mem C v).mpr hv)⟩

theorem repsOf_threshold (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (C : List V) (t : Nat) :
    (repsOf A C).length≤t ↔
      ∀ reps : List V,reps.Nodup → reps⊆C → Separated A C reps → reps.length≤t := by
  obtain ⟨hsub,hn,hs,hc⟩ := repsOf_correct A C
  constructor
  · intro ht reps hrn hr hs'
    apply Nat.le_trans _ ht
    exact separated_le_cover A sym C reps _ hrn hr hsub hs'
      (fun v hv=>hc v (hr hv))
  · intro h
    exact h _ hn hsub hs

def badRoot (A : V→V→Bool) (t : Nat) (vs : List V) (r : V) : Bool :=
  decide (t<(repsOf A (componentList A vs r)).length)

def wholeComponentOracle (A : V→V→Bool) (t : Nat) (vs : List V) : Option (List V) :=
  (vs.find? (badRoot A t vs)).map (componentList A vs)

theorem wholeComponentOracle_some (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs W : List V) (h : wholeComponentOracle A t vs=some W) :
    BadConnected A t vs W := by
  unfold wholeComponentOracle at h
  cases he : vs.find? (badRoot A t vs) with
  | none => simp [he] at h
  | some r =>
    have hr := List.mem_of_find?_eq_some he
    have hb := List.find?_some he
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst W
    have hc := componentList_correct A sym vs r hr
    obtain ⟨hsub,hn,hs,_⟩ := repsOf_correct A (componentList A vs r)
    exact ⟨hc.2.1,component_connected A sym vs _ r hc,_,hn,hsub,hs,of_decide_eq_true hb⟩

theorem wholeComponentOracle_none (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) (vs : List V) :
    wholeComponentOracle A t vs=none ↔ Good A t vs := by
  constructor
  · intro he
    apply (good_iff_components A sym t vs).mpr
    intro C r hc reps hn hsub hs
    have hr := hc.2.1 hc.1
    have hf : vs.find? (badRoot A t vs)=none := by
      unfold wholeComponentOracle at he
      cases h : vs.find? (badRoot A t vs) with
      | none => rfl
      | some r=>simp [h] at he
    have hbad := List.find?_eq_none.mp hf r hr
    have hlen : (repsOf A (componentList A vs r)).length≤t := by
      unfold badRoot at hbad
      by_cases hl : t < (repsOf A (componentList A vs r)).length
      · exact False.elim (hbad (decide_eq_true hl))
      · omega
    have hc' := componentList_correct A sym vs r hr
    have hCC : C⊆componentList A vs r := fun v hv=>
      (hc'.2.2 v (hc.2.1 hv)).mpr ((hc.2.2 v (hc.2.1 hv)).mp hv)
    exact (repsOf_threshold A sym _ t).mp hlen reps hn
      (fun v hv=>hCC (hsub hv)) (separated_mono A hCC hs)
  · intro hg
    cases he : wholeComponentOracle A t vs with
    | none => rfl
    | some W => exact False.elim (hg ⟨W,wholeComponentOracle_some A sym t vs W he⟩)

theorem wholeComponentOracle_valid (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t : Nat) : OracleValid (Good A t) (wholeComponentOracle A t) :=
  graph_oracle_valid A t _ (wholeComponentOracle_none A sym t)
    (wholeComponentOracle_some A sym t)

/-- Actual executable recognition from raw graph adjacency and vertex
list. Uses whole bad components, hence not yet the small-obstruction
FPT search tree. -/
def recognizeWhole (A : V→V→Bool) (t k : Nat) (vs : List V) : Option (List V) :=
  search (wholeComponentOracle A t) k vs

theorem recognizeWhole_correct (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs ds : List V) (h : recognizeWhole A t k vs=some ds) :
    ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧ GoodComponents A t (survivors vs ds) := by
  obtain ⟨hn,hs,hl,hg⟩ := search_sound (Good A t) _ (wholeComponentOracle_valid A sym t)
    k vs ds h
  exact ⟨hn,hs,hl,(good_iff_components A sym t _).mp hg⟩

theorem recognizeWhole_failure_iff (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (t k : Nat) (vs : List V) :
    recognizeWhole A t k vs=none ↔
      ¬ ∃ ds : List V,ds.Nodup ∧ ds⊆vs ∧ ds.length≤k ∧
        GoodComponents A t (survivors vs ds) :=
  graph_search_failure_iff A sym t k vs _ (wholeComponentOracle_none A sym t)
    (wholeComponentOracle_some A sym t)

#print axioms dedup_mem
#print axioms dedup_nodup
#print axioms repsOf_correct
#print axioms repsOf_threshold
#print axioms wholeComponentOracle_some
#print axioms wholeComponentOracle_none
#print axioms wholeComponentOracle_valid
#print axioms recognizeWhole_correct
#print axioms recognizeWhole_failure_iff
end GraphDeletionBridge
