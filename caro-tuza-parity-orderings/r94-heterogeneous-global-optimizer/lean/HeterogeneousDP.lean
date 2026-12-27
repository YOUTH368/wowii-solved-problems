/- SPDX-License-Identifier: MIT -/
import HeterogeneousObjective
import FastGraphDP

namespace ComponentOrderCost
open SixSignatureDP ExactMinPlus
def heterogeneousEntry (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (cv : List Vertex) (j : Nat) (word : List Vertex) : LocalEntry :=
  { signature := componentVector B A C cv j word,
    cost := selectedSignatureCost B A C pen j [] word,
    witness := [word] }

def heterogeneousRows (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) : List (List LocalEntry) :=
  ids.map (fun j => (options j).map (heterogeneousEntry B A C pen cv j))

theorem heterogeneous_choices_from_local (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) (loc : Nat → List Vertex)
    (hm : ∀ j ∈ ids, loc j ∈ options j) :
    RowChoices (heterogeneousRows B A C pen cv ids options)
      (ids.map (fun j => heterogeneousEntry B A C pen cv j (loc j))) := by
  induction ids with
  | nil => exact .nil
  | cons j ids ih =>
    apply RowChoices.cons
    · exact List.mem_map.mpr ⟨loc j,hm j List.mem_cons_self,rfl⟩
    · exact ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))

theorem heterogeneous_choices_to_local (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (cv : List Vertex) (ids : List Nat)
    (options : Nat → List (List Vertex)) (entries : List LocalEntry)
    (hn : ids.Nodup)
    (h : RowChoices (heterogeneousRows B A C pen cv ids options) entries) :
    ∃ loc : Nat → List Vertex, (∀ j ∈ ids, loc j ∈ options j) ∧
      entries = ids.map (fun j => heterogeneousEntry B A C pen cv j (loc j)) := by
  induction ids generalizing entries with
  | nil =>
    cases h
    exact ⟨fun _ => [],by simp,rfl⟩
  | cons j ids ih =>
    have hn' := List.nodup_cons.mp hn
    cases h with
    | cons ha htail =>
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      obtain ⟨loc,hm,he⟩ := ih _ hn'.2 htail
      let loc' := fun i => if i=j then w else loc i
      have hloc : ∀ i ∈ ids, loc' i = loc i := by
        intro i hi
        have hne : i ≠ j := fun he => hn'.1 (he ▸ hi)
        simp [loc',hne]
      refine ⟨loc',?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · simpa [loc'] using hw
        · rw [hloc i hi]
          exact hm i hi
      · simp only [List.map_cons,loc',if_true]
        rw [he]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact congrArg (heterogeneousEntry B A C pen cv i) (hloc i hi).symm

theorem heterogeneous_entry_list_value
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (hcv : ∀ v ∈ cv, isCover v = true) :
    let as := ids.map (fun j => heterogeneousEntry B A C pen cv j (loc j))
    (as.map Entry.cost).sum +
        heterogeneousVectorPenalty pen cv ((as.map Entry.signature).foldl combineVector
          (startEntry B A C cv).signature) =
      heterogeneousObjective B A C pen ids cv loc := by
  dsimp
  rw [heterogeneousObjective_vector B A C pen ids cv loc hcv]
  simp only [List.map_map,Function.comp_def,heterogeneousEntry,startEntry]
  omega

def heterogeneousExhaustiveRow (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (vertices cv : List Vertex) (j : Nat) : List LocalEntry :=
  (actualOptions vertices cv j).map (heterogeneousEntry B A C pen cv j)

def heterogeneousFixedEntry (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (cv : List Vertex) (fast : Nat→List LocalEntry) :
    Option LocalEntry :=
  chooseMinimum (heterogeneousVectorPenalty pen cv) (dp combineVector [startEntry B A C cv] (ids.map fast))

/-- Reconstruct the actual optimum word for a fixed cover order from a
replacement local table with real witnesses and signature dominance. -/
theorem heterogeneousFixedEntry_correct
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices cv : List Vertex) (fast : Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hcv : (vertices.filter isCover).Perm cv)
    (hr : ∀ j∈ids, fast j⊆heterogeneousExhaustiveRow B A C pen vertices cv j ∧
      Dominates (fast j) (heterogeneousExhaustiveRow B A C pen vertices cv j))
    (z : LocalEntry) (hz : heterogeneousFixedEntry B A C pen ids cv fast=some z) :
    let order := mergeWitnessWords ids cv z.witness
    vertices.Perm order ∧ order.filter isCover=cv ∧
      signatureMaskCost B A C pen (fun _=>true) [] order=z.cost+heterogeneousVectorPenalty pen cv z.signature ∧
      ∀ ys, vertices.Perm ys → ys.filter isCover=cv →
        signatureMaskCost B A C pen (fun _=>true) [] order≤signatureMaskCost B A C pen (fun _=>true) [] ys := by
  obtain ⟨hmem,hopt⟩ := (replacement_optimizer combineVector (heterogeneousVectorPenalty pen cv) ids fast
    (heterogeneousExhaustiveRow B A C pen vertices cv) [startEntry B A C cv] hr).2 z hz
  obtain ⟨x,hx,as,hchoices,he⟩ := (raw_iff_choices combineVector _ _ _).mp hmem
  have hx' : x=startEntry B A C cv := by simpa using hx
  subst x
  obtain ⟨loc,hloc,has⟩ := heterogeneous_choices_to_local B A C pen cv ids (actualOptions vertices cv) as hi hchoices
  have hword : z.witness=ids.map loc := by
    rw [← he,chosen_witness_fold,has]
    simp [startEntry,heterogeneousEntry,List.map_map,Function.comp_def,flatten_singletons]
  have hcn := hcv.nodup (List.Pairwise.filter _ hn)
  have hc : ∀ v∈cv, isCover v=true := fun v hv=>(List.mem_filter.mp (hcv.mem_iff.mpr hv)).2
  have hl := fun j hj => actualOptions_valid vertices cv hn j _ (hloc j hj)
  have hmerge : mergeWitnessWords ids cv z.witness = zipperComponent ids cv loc := by
    rw [hword,mergeWitnessWords_eq]
  obtain ⟨hzn,hzc,hzr,hzm⟩ := zipperComponent_exact ids hi cv loc hcn hc hl
  have hg : globalFeasible ids cv (actualOptions vertices cv) (zipperComponent ids cv loc) := by
    refine ⟨hzn,hzc,?_,?_⟩
    · intro j hj
      rw [hzr j hj]
      exact hloc j hj
    · intro j u hu
      rcases (hzm (.outside j u)).mp hu with h|⟨i,ihi,h⟩
      · have H := hc _ h
        contradiction
      · have H := (hl i ihi).2.2 _ h
        exact (beq_iff_eq.mp H : j=i).symm ▸ ihi
  obtain ⟨hperm,hcover⟩ := (exhaustive_feasible_iff vertices cv _ ids hn hids hcv).mp hg
  have hscore : z.cost + heterogeneousVectorPenalty pen cv z.signature =
      heterogeneousObjective B A C pen ids cv loc := by
    rw [← he,chosen_cost_fold,chosen_signature_fold,has]
    simpa only [startEntry,Nat.zero_add] using heterogeneous_entry_list_value B A C pen ids cv loc hc
  have hval : signatureMaskCost B A C pen (fun _=>true) [] (mergeWitnessWords ids cv z.witness) =
      z.cost+heterogeneousVectorPenalty pen cv z.signature := by
    rw [hmerge,actual_heterogeneous_from_flags B A C pen ids hi _ cv loc hzn hg.2.2.2 hzc hzr,hscore]
  dsimp
  refine ⟨hmerge.symm ▸ hperm,hmerge.symm ▸ hcover,hval,?_⟩
  intro ys hyp hyc
  let loc' := fun j=>ys.filter (localView j)
  have hyfeas := (exhaustive_feasible_iff vertices cv ys ids hn hids hcv).mpr ⟨hyp,hyc⟩
  have hc' := heterogeneous_choices_from_local B A C pen cv ids (actualOptions vertices cv) loc' hyfeas.2.2.1
  let as' := ids.map (fun j=>heterogeneousEntry B A C pen cv j (loc' j))
  let y := as'.foldl (advance combineVector) (startEntry B A C cv)
  have hy : y∈raw combineVector [startEntry B A C cv] (ids.map (heterogeneousExhaustiveRow B A C pen vertices cv)) :=
    (raw_iff_choices combineVector _ _ _).mpr ⟨_,List.mem_cons_self,as',hc',rfl⟩
  have hopt' := hopt y hy
  rw [hval,actual_heterogeneous_from_flags B A C pen ids hi ys cv loc' hyfeas.1 hyfeas.2.2.2 hyc
    (fun _ _=>rfl),←heterogeneous_entry_list_value B A C pen ids cv loc' hc]
  unfold y at hopt'
  rw [chosen_cost_fold,chosen_signature_fold] at hopt'
  simpa only [as',startEntry,Nat.zero_add] using hopt'


#print axioms heterogeneous_choices_from_local
#print axioms heterogeneous_choices_to_local
#print axioms heterogeneous_entry_list_value
#print axioms heterogeneousFixedEntry_correct
end ComponentOrderCost
