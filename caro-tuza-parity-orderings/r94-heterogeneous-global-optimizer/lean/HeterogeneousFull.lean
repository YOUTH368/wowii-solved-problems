/- SPDX-License-Identifier: MIT -/
import HeterogeneousDP
namespace ComponentOrderCost
open SixSignatureDP ExactMinPlus
def attachChargedCover (pen : Vertex → Flag → Nat) (cv : List Vertex) (z : LocalEntry) : LocalEntry :=
  {attachCover cv z with cost := z.cost + heterogeneousVectorPenalty pen cv z.signature}

theorem heterogeneousFixedEntry_exists
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices cv : List Vertex) (fast : Nat→List LocalEntry)
    (hn : vertices.Nodup) (_hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hcv : (vertices.filter isCover).Perm cv)
    (hr : ∀ j∈ids, fast j⊆heterogeneousExhaustiveRow B A C pen vertices cv j ∧
      Dominates (fast j) (heterogeneousExhaustiveRow B A C pen vertices cv j)) :
    ∃ z, heterogeneousFixedEntry B A C pen ids cv fast=some z := by
  obtain ⟨zs,hp,hc⟩ := cover_order_extend vertices cv hn hcv
  have hf := (exhaustive_feasible_iff vertices cv zs ids hn hids hcv).mpr ⟨hp,hc⟩
  let loc := fun j => zs.filter (localView j)
  let as := ids.map (fun j => heterogeneousEntry B A C pen cv j (loc j))
  have hc' := heterogeneous_choices_from_local B A C pen cv ids (actualOptions vertices cv) loc hf.2.2.1
  let z := as.foldl (advance combineVector) (startEntry B A C cv)
  have hm : z∈raw combineVector [startEntry B A C cv] (ids.map (heterogeneousExhaustiveRow B A C pen vertices cv)) :=
    (raw_iff_choices combineVector _ _ _).mpr ⟨_,List.mem_cons_self,as,hc',rfl⟩
  cases he : heterogeneousFixedEntry B A C pen ids cv fast with
  | some y => exact ⟨y,rfl⟩
  | none =>
    have he' := (replacement_optimizer combineVector (heterogeneousVectorPenalty pen cv) ids fast
      (heterogeneousExhaustiveRow B A C pen vertices cv) [startEntry B A C cv] hr).1.mp he
    change z∈raw combineVector [startEntry B A C cv] (ids.map (heterogeneousExhaustiveRow B A C pen vertices cv)) at hm
    rw [he'] at hm
    contradiction

def heterogeneousCoverResults (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : List LocalEntry :=
  (ParityAutomaton.allPermutations (vertices.filter isCover)).filterMap
    (fun cv=>(heterogeneousFixedEntry B A C pen ids cv (fast cv)).map (attachChargedCover pen cv))

def heterogeneousFullEntry (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : Option LocalEntry :=
  chooseMinimum (fun _ => 0) (heterogeneousCoverResults B A C pen ids vertices fast)

def heterogeneousFullOrder (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) : Option (List Vertex) :=
  (heterogeneousFullEntry B A C pen ids vertices fast).map (reconstructOrder ids)

theorem heterogeneousCoverResults_exact (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry) (r : LocalEntry) :
    r∈heterogeneousCoverResults B A C pen ids vertices fast ↔
    ∃ cv z, (vertices.filter isCover).Perm cv ∧
      heterogeneousFixedEntry B A C pen ids cv (fast cv)=some z ∧ attachChargedCover pen cv z=r := by
  unfold heterogeneousCoverResults
  constructor
  · intro h
    obtain ⟨cv,hcv,he⟩ := List.mem_filterMap.mp h
    cases hz : heterogeneousFixedEntry B A C pen ids cv (fast cv) with
    | none => simp [hz] at he
    | some z => exact ⟨cv,z,(ParityAutomaton.allPermutations_exact _ _).mp hcv,hz,by simpa [hz] using he⟩
  · rintro ⟨cv,z,hcv,hz,rfl⟩
    exact List.mem_filterMap.mpr ⟨cv,(ParityAutomaton.allPermutations_exact _ _).mpr hcv,by simp [hz]⟩

/-- Any sound, signature-dominating physical row provider gives an actual
executable global optimum on the entire input graph. This includes a
certified complete integer-flow oracle provider. -/
theorem heterogeneousFullEntry_correct
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hr : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      fast cv j⊆heterogeneousExhaustiveRow B A C pen vertices cv j ∧
      Dominates (fast cv j) (heterogeneousExhaustiveRow B A C pen vertices cv j))
    (r : LocalEntry) (h : heterogeneousFullEntry B A C pen ids vertices fast=some r) :
    vertices.Perm (reconstructOrder ids r) ∧
      signatureMaskCost B A C pen (fun _=>true) [] (reconstructOrder ids r)=r.cost ∧
      ∀ ys,vertices.Perm ys →
        signatureMaskCost B A C pen (fun _=>true) [] (reconstructOrder ids r)≤signatureMaskCost B A C pen (fun _=>true) [] ys := by
  obtain ⟨hm,hopt⟩ := (chooseMinimum_spec (fun _ => 0)
    (heterogeneousCoverResults B A C pen ids vertices fast)).2 r h
  obtain ⟨cv,z,hcv,hz,he⟩ := (heterogeneousCoverResults_exact B A C pen ids vertices fast r).mp hm
  obtain ⟨hp,_,hscore,hfixed⟩ := heterogeneousFixedEntry_correct B A C pen ids vertices cv (fast cv)
    hn hi hids hcv (hr cv hcv) z hz
  have hrec : reconstructOrder ids r=mergeWitnessWords ids cv z.witness := by
    rw [←he];rfl
  have hscore' : signatureMaskCost B A C pen (fun _=>true) [] (reconstructOrder ids r)=r.cost := by
    rw [hrec,hscore,←he];rfl
  refine ⟨hrec.symm ▸ hp,hscore',?_⟩
  intro ys hy
  let cv' := ys.filter isCover
  have hcv' : (vertices.filter isCover).Perm cv' := hy.filter _
  obtain ⟨z',hz'⟩ := heterogeneousFixedEntry_exists B A C pen ids vertices cv' (fast cv') hn hi hids hcv' (hr cv' hcv')
  obtain ⟨_,_,hscore'',hfixed'⟩ := heterogeneousFixedEntry_correct B A C pen ids vertices cv' (fast cv')
    hn hi hids hcv' (hr cv' hcv') z' hz'
  have hm' := (heterogeneousCoverResults_exact B A C pen ids vertices fast (attachChargedCover pen cv' z')).mpr ⟨cv',z',hcv',hz',rfl⟩
  have hs := hopt _ hm'
  have hs' : signatureMaskCost B A C pen (fun _=>true) [] (reconstructOrder ids r)≤
      signatureMaskCost B A C pen (fun _=>true) [] (mergeWitnessWords ids cv' z'.witness) := by
    rw [hscore',hscore'']
    simpa [attachChargedCover,attachCover] using hs
  exact Nat.le_trans hs' (hfixed' ys hy rfl)

theorem heterogeneousFullEntry_exists
    (B : Nat→Nat→Bool) (A C : Nat→Nat→Nat→Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (vertices : List Vertex)
    (fast : List Vertex→Nat→List LocalEntry)
    (hn : vertices.Nodup) (hi : ids.Nodup)
    (hids : ∀ j u, Vertex.outside j u∈vertices → j∈ids)
    (hr : ∀ cv,(vertices.filter isCover).Perm cv → ∀ j∈ids,
      fast cv j⊆heterogeneousExhaustiveRow B A C pen vertices cv j ∧
      Dominates (fast cv j) (heterogeneousExhaustiveRow B A C pen vertices cv j)) :
    ∃ r, heterogeneousFullEntry B A C pen ids vertices fast=some r := by
  let cv := vertices.filter isCover
  obtain ⟨z,hz⟩ := heterogeneousFixedEntry_exists B A C pen ids vertices cv (fast cv) hn hi hids
    (List.Perm.refl _) (hr cv (List.Perm.refl _))
  have hm := (heterogeneousCoverResults_exact B A C pen ids vertices fast (attachChargedCover pen cv z)).mpr
    ⟨cv,z,List.Perm.refl _,hz,rfl⟩
  cases he : heterogeneousFullEntry B A C pen ids vertices fast with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have hnil := (chooseMinimum_spec (fun _ => 0) (heterogeneousCoverResults B A C pen ids vertices fast)).1.mp he
    rw [hnil] at hm
    contradiction


#print axioms heterogeneousFixedEntry_exists
#print axioms heterogeneousCoverResults_exact
#print axioms heterogeneousFullEntry_correct
#print axioms heterogeneousFullEntry_exists
end ComponentOrderCost
