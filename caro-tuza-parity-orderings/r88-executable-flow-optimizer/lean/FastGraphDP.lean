/- SPDX-License-Identifier: MIT -/
import DPReplacement
import ExecutableGraphWitness

namespace ComponentOrderCost
open ExactMinPlus SixSignatureDP

def exhaustiveRow (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (vertices cv : List Vertex) (j : Nat) : List LocalEntry :=
  (actualOptions vertices cv j).map (makeLocalEntry B A C typeB cv j)

def fastFixedEntry (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex) (fast : Nat→List LocalEntry) :
    Option LocalEntry :=
  chooseMinimum (vectorPenalty typeB) (dp combineVector [startEntry B A C cv] (ids.map fast))

/-- Reconstruct the actual optimum word for a fixed cover order from a
replacement local table with real witnesses and signature dominance. -/
theorem fastFixedEntry_correct
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices cv : List Vertex) (fast : Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hcv : (vertices.filter isCover).Perm cv)
    (hr : ∀ j∈ids, fast j⊆exhaustiveRow B A C typeB vertices cv j ∧
      Dominates (fast j) (exhaustiveRow B A C typeB vertices cv j))
    (z : LocalEntry) (hz : fastFixedEntry B A C typeB ids cv fast=some z) :
    let order := mergeWitnessWords ids cv z.witness
    vertices.Perm order ∧ order.filter isCover=cv ∧
      maskCost B A C typeB (fun _=>true) [] order=z.cost+vectorPenalty typeB z.signature ∧
      ∀ ys, vertices.Perm ys → ys.filter isCover=cv →
        maskCost B A C typeB (fun _=>true) [] order≤maskCost B A C typeB (fun _=>true) [] ys := by
  obtain ⟨hmem,hopt⟩ := (replacement_optimizer combineVector (vectorPenalty typeB) ids fast
    (exhaustiveRow B A C typeB vertices cv) [startEntry B A C cv] hr).2 z hz
  obtain ⟨x,hx,as,hchoices,he⟩ := (raw_iff_choices combineVector _ _ _).mp hmem
  have hx' : x=startEntry B A C cv := by simpa using hx
  subst x
  obtain ⟨loc,hloc,has⟩ := choices_to_local B A C typeB cv ids (actualOptions vertices cv) as hi hchoices
  have hword : z.witness=ids.map loc := by
    rw [← he,chosen_witness_fold,has]
    simp [startEntry,makeLocalEntry,List.map_map,Function.comp_def,flatten_singletons]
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
  have hscore : z.cost + vectorPenalty typeB z.signature =
      localFlagObjective B A C typeB ids cv loc := by
    rw [← he,chosen_cost_fold,chosen_signature_fold,has]
    simpa only [startEntry,Nat.zero_add] using entry_list_value B A C typeB ids cv loc hc
  have hval : maskCost B A C typeB (fun _=>true) [] (mergeWitnessWords ids cv z.witness) =
      z.cost+vectorPenalty typeB z.signature := by
    rw [hmerge,zipperComponent_cost B A C typeB ids hi cv loc hcn hc hl,hscore]
  dsimp
  refine ⟨hmerge.symm ▸ hperm,hmerge.symm ▸ hcover,hval,?_⟩
  intro ys hyp hyc
  let loc' := fun j=>ys.filter (localView j)
  have hyfeas := (exhaustive_feasible_iff vertices cv ys ids hn hids hcv).mpr ⟨hyp,hyc⟩
  have hc' := choices_from_local B A C typeB cv ids (actualOptions vertices cv) loc' hyfeas.2.2.1
  let as' := ids.map (fun j=>makeLocalEntry B A C typeB cv j (loc' j))
  let y := as'.foldl (advance combineVector) (startEntry B A C cv)
  have hy : y∈raw combineVector [startEntry B A C cv] (ids.map (exhaustiveRow B A C typeB vertices cv)) :=
    (raw_iff_choices combineVector _ _ _).mpr ⟨_,List.mem_cons_self,as',hc',rfl⟩
  have hopt' := hopt y hy
  rw [hval,actual_objective_from_flags B A C typeB ids hi ys cv loc' hyfeas.1 hyfeas.2.2.2 hyc
    (fun _ _=>rfl),←entry_list_value B A C typeB ids cv loc' hc]
  unfold y at hopt'
  rw [chosen_cost_fold,chosen_signature_fold] at hopt'
  simpa only [as',startEntry,Nat.zero_add] using hopt'

theorem fastFixedEntry_exists
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices cv : List Vertex) (fast : Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hcv : (vertices.filter isCover).Perm cv)
    (hr : ∀ j∈ids, fast j⊆exhaustiveRow B A C typeB vertices cv j ∧
      Dominates (fast j) (exhaustiveRow B A C typeB vertices cv j)) :
    ∃ z, fastFixedEntry B A C typeB ids cv fast=some z := by
  obtain ⟨z,hz⟩ := fixed_cover_optimizer_exists B A C typeB ids vertices cv hn hi hids hcv
  have hm := ((optimizer_exact combineVector (vectorPenalty typeB) _
    (localRows B A C typeB cv ids (actualOptions vertices cv))).2 z hz).1
  cases he : fastFixedEntry B A C typeB ids cv fast with
  | some y => exact ⟨y,rfl⟩
  | none =>
    have he' := (replacement_optimizer combineVector (vectorPenalty typeB) ids fast
      (exhaustiveRow B A C typeB vertices cv) [startEntry B A C cv] hr).1.mp he
    change z∈raw combineVector [startEntry B A C cv] (ids.map (exhaustiveRow B A C typeB vertices cv)) at hm
    rw [he'] at hm
    contradiction

def fastCoverResults (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : List LocalEntry :=
  (ParityAutomaton.allPermutations (vertices.filter isCover)).filterMap
    (fun cv=>(fastFixedEntry B A C typeB ids cv (fast cv)).map (attachCover cv))

def fastFullEntry (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : Option LocalEntry :=
  chooseMinimum (vectorPenalty typeB) (fastCoverResults B A C typeB ids vertices fast)

def fastFullOrder (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : Option (List Vertex) :=
  (fastFullEntry B A C typeB ids vertices fast).map (reconstructOrder ids)

theorem fastCoverResults_exact (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) (r : LocalEntry) :
    r∈fastCoverResults B A C typeB ids vertices fast ↔
    ∃ cv z, (vertices.filter isCover).Perm cv ∧
      fastFixedEntry B A C typeB ids cv (fast cv)=some z ∧ attachCover cv z=r := by
  unfold fastCoverResults
  constructor
  · intro h
    obtain ⟨cv,hcv,he⟩ := List.mem_filterMap.mp h
    cases hz : fastFixedEntry B A C typeB ids cv (fast cv) with
    | none => simp [hz] at he
    | some z => exact ⟨cv,z,(ParityAutomaton.allPermutations_exact _ _).mp hcv,hz,by simpa [hz] using he⟩
  · rintro ⟨cv,z,hcv,hz,rfl⟩
    exact List.mem_filterMap.mpr ⟨cv,(ParityAutomaton.allPermutations_exact _ _).mpr hcv,by simp [hz]⟩

/-- Any sound, signature-dominating physical row provider gives an actual
executable global optimum on the entire input graph. This includes a
certified complete integer-flow oracle provider. -/
theorem fastFullEntry_correct
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hr : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      fast cv j⊆exhaustiveRow B A C typeB vertices cv j ∧
      Dominates (fast cv j) (exhaustiveRow B A C typeB vertices cv j))
    (r : LocalEntry) (h : fastFullEntry B A C typeB ids vertices fast=some r) :
    vertices.Perm (reconstructOrder ids r) ∧
      maskCost B A C typeB (fun _=>true) [] (reconstructOrder ids r)=r.cost+vectorPenalty typeB r.signature ∧
      ∀ ys,vertices.Perm ys →
        maskCost B A C typeB (fun _=>true) [] (reconstructOrder ids r)≤maskCost B A C typeB (fun _=>true) [] ys := by
  obtain ⟨hm,hopt⟩ := (chooseMinimum_spec (vectorPenalty typeB)
    (fastCoverResults B A C typeB ids vertices fast)).2 r h
  obtain ⟨cv,z,hcv,hz,he⟩ := (fastCoverResults_exact B A C typeB ids vertices fast r).mp hm
  obtain ⟨hp,_,hscore,hfixed⟩ := fastFixedEntry_correct B A C typeB ids vertices cv (fast cv)
    hn hi hids hcv (hr cv hcv) z hz
  have hrec : reconstructOrder ids r=mergeWitnessWords ids cv z.witness := by
    rw [←he];rfl
  have hscore' : maskCost B A C typeB (fun _=>true) [] (reconstructOrder ids r)=r.cost+vectorPenalty typeB r.signature := by
    rw [hrec,hscore,←he];rfl
  refine ⟨hrec.symm ▸ hp,hscore',?_⟩
  intro ys hy
  let cv' := ys.filter isCover
  have hcv' : (vertices.filter isCover).Perm cv' := hy.filter _
  obtain ⟨z',hz'⟩ := fastFixedEntry_exists B A C typeB ids vertices cv' (fast cv') hn hi hids hcv' (hr cv' hcv')
  obtain ⟨_,_,hscore'',hfixed'⟩ := fastFixedEntry_correct B A C typeB ids vertices cv' (fast cv')
    hn hi hids hcv' (hr cv' hcv') z' hz'
  have hm' := (fastCoverResults_exact B A C typeB ids vertices fast (attachCover cv' z')).mpr ⟨cv',z',hcv',hz',rfl⟩
  have hs := hopt _ hm'
  have hs' : maskCost B A C typeB (fun _=>true) [] (reconstructOrder ids r)≤
      maskCost B A C typeB (fun _=>true) [] (mergeWitnessWords ids cv' z'.witness) := by
    rw [hscore',hscore'']
    exact hs
  exact Nat.le_trans hs' (hfixed' ys hy rfl)

theorem fastFullEntry_exists
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (typeB : Bool) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hr : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      fast cv j⊆exhaustiveRow B A C typeB vertices cv j ∧
      Dominates (fast cv j) (exhaustiveRow B A C typeB vertices cv j)) :
    ∃ r, fastFullEntry B A C typeB ids vertices fast=some r := by
  let cv := vertices.filter isCover
  obtain ⟨z,hz⟩ := fastFixedEntry_exists B A C typeB ids vertices cv (fast cv) hn hi hids
    (List.Perm.refl _) (hr cv (List.Perm.refl _))
  have hm := (fastCoverResults_exact B A C typeB ids vertices fast (attachCover cv z)).mpr
    ⟨cv,z,List.Perm.refl _,hz,rfl⟩
  cases he : fastFullEntry B A C typeB ids vertices fast with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have hnil := (chooseMinimum_spec (vectorPenalty typeB) (fastCoverResults B A C typeB ids vertices fast)).1.mp he
    rw [hnil] at hm
    contradiction

#print axioms fastFixedEntry_correct
#print axioms fastFixedEntry_exists
#print axioms fastCoverResults_exact
#print axioms fastFullEntry_correct
#print axioms fastFullEntry_exists
end ComponentOrderCost
