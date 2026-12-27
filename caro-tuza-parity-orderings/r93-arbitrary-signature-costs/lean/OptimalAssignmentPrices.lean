/- SPDX-License-Identifier: MIT -/
import ClosedCycleReduction
import BoundedShortestPrices
import AssignmentExchange
namespace AssignmentPrices
open DirectedEuler
variable {V C : Type} [DecidableEq V] [DecidableEq C]

def exchangeSrc (a : V→C) (e : V×C) : C := a e.1

def exchangeWeight (cost : V→C→Int) (a : V→C) (e : V×C) : Int :=
  cost e.1 e.2-cost e.1 (a e.1)

def exchangeArcs (vs : List V) (cs : List C) : List (V×C) :=
  vs.flatMap (fun v=>cs.map (fun c=>(v,c)))

omit [DecidableEq V] [DecidableEq C] in
theorem exchangeArcs_mem (vs : List V) (cs : List C) (e : V×C) :
    e∈exchangeArcs vs cs ↔ e.1∈vs ∧ e.2∈cs := by
  obtain ⟨v,c⟩:=e
  simp [exchangeArcs,List.mem_flatMap,List.mem_map]

omit [DecidableEq V] [DecidableEq C] in
theorem exchange_source_nodup (a : V→C) (xs : List (V×C))
    (hn : (xs.map (exchangeSrc a)).Nodup) : (xs.map Prod.fst).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  have hpair := List.nodup_iff_pairwise_ne.mp hn
  rw [List.pairwise_map] at hpair ⊢
  exact List.Pairwise.imp (fun {x y} h he=>h (congrArg a he)) hpair

omit [DecidableEq V] [DecidableEq C] in
theorem exchange_weight_sum (cost : V→C→Int) (a : V→C) (xs : List (V×C)) :
    walkWeight (exchangeWeight cost a) xs =
    (xs.map (fun e=>cost e.1 e.2)).sum-charge cost a (xs.map Prod.fst) := by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    simp only [walkWeight,List.map_cons,List.sum_cons,exchangeWeight,charge] at ih ⊢
    omega

/-- Optimal physical quota assignment rules out any negative simple cycle
in its actual exchange digraph. Distinct source categories ensure the
cycle moves distinct physical vertices. -/
theorem optimal_no_negative_simple (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (hn : vs.Nodup) (ha : ∀ v∈vs,a v∈cs)
    (hopt : ∀ b : V→C, (∀ v∈vs,b v∈cs) →
      (∀ c,quota a vs c=quota b vs c) → charge cost a vs≤charge cost b vs) :
    ∀ x es, Walk (exchangeSrc a) Prod.snd x x es → es⊆exchangeArcs vs cs →
      (es.map (exchangeSrc a)).Nodup → 0≤walkWeight (exchangeWeight cost a) es := by
  intro x es hw hs hN
  have hnEs := exchange_source_nodup a es hN
  let moved := es.map Prod.fst
  let rest := vs.filter (fun v=>!(decide (v∈moved)))
  have hm : moved⊆vs := by
    intro v hv
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hv
    exact heq ▸ ((exchangeArcs_mem vs cs e).mp (hs he)).1
  have hr : ∀ v∈rest,v∉moved := by
    intro v hv
    simpa [rest] using (List.mem_filter.mp hv).2
  have hp : vs.Perm (moved++rest) := by
    have hfilter : (vs.filter (fun v=>decide (v∈moved))).Perm moved := by
      apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hn) hnEs).mpr
      intro v
      rw [List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h=>h.2,fun h=>⟨hm h,h⟩⟩
    exact (List.filter_append_perm (fun v=>decide (v∈moved)) vs).symm.trans
      (hfilter.append_right rest)
  by_cases hgood : 0≤walkWeight (exchangeWeight cost a) es
  · exact hgood
  · have hg := exchange_weight_sum cost a es
    have hlt : (es.map (fun e=>cost e.1 e.2)).sum<charge cost a moved := by
      change _<charge cost a (es.map Prod.fst)
      omega
    have hcat : (moved.map a).Perm (es.map Prod.snd) := by
      rw [show moved = es.map Prod.fst from rfl,List.map_map]
      exact closed_sources_perm hw
    have ⟨hq,hlt'⟩ := exchange_improves cost a es rest vs hnEs hr hp hcat hlt
    have hb : ∀ v∈vs,reassign a es v∈cs := by
      intro v hv
      by_cases hm' : v∈moved
      · obtain ⟨e,he,heq⟩ := List.mem_map.mp hm'
        obtain ⟨u,c⟩ := e
        change u=v at heq
        subst u
        rw [reassign_at a es hnEs v c he]
        exact ((exchangeArcs_mem vs cs (v,c)).mp (hs he)).2
      · rw [reassign_outside a es v hm']
        exact ha v hv
    have hoo := hopt (reassign a es) hb hq
    omega

theorem optimal_no_negative_closed (cost : V→C→Int) (a : V→C)
    (vs : List V) (cs : List C) (hn : vs.Nodup) (ha : ∀ v∈vs,a v∈cs)
    (hopt : ∀ b : V→C, (∀ v∈vs,b v∈cs) →
      (∀ c,quota a vs c=quota b vs c) → charge cost a vs≤charge cost b vs) :
    ∀ x es, Walk (exchangeSrc a) Prod.snd x x es → es⊆exchangeArcs vs cs →
       0≤walkWeight (exchangeWeight cost a) es :=
  no_negative_closed_of_simple _ _ (optimal_no_negative_simple cost a vs cs hn ha hopt)

#print axioms exchangeArcs_mem
#print axioms exchange_source_nodup
#print axioms exchange_weight_sum
#print axioms optimal_no_negative_simple
#print axioms optimal_no_negative_closed
end AssignmentPrices
