/- SPDX-License-Identifier: MIT -/
import ComponentOracle

namespace GraphDeletionBridge
open NeighborhoodObstruction LinearTwinAnchors
variable {V : Type} [BEq V] [LawfulBEq V]

omit [LawfulBEq V] in
theorem reachTo_sublist (A : V→V→Bool) (vs : List V) (r : V) (n : Nat) :
    (reachTo A vs r n).Sublist vs := by
  cases n <;> exact List.filter_sublist

omit [LawfulBEq V] in
theorem componentList_nodup (A : V→V→Bool) (vs : List V) (r : V)
    (hn : vs.Nodup) : (componentList A vs r).Nodup :=
  (reachTo_sublist A vs r vs.length).nodup hn

omit [BEq V] [LawfulBEq V] in
theorem filter_eq_of_membership (vs : List V) (p q : V→Bool)
    (h : ∀ x∈vs,x∈vs.filter p ↔ x∈vs.filter q) :
    vs.filter p=vs.filter q := by
  apply List.filter_congr
  intro x hx
  have hiff := h x hx
  simp only [List.mem_filter,hx,true_and] at hiff
  cases hp : p x <;> cases hq : q x <;> simp_all

theorem componentList_eq_of_reachable (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs : List V) (r s : V)
    (h : ∃ xs,VPath A vs r s xs) :
    componentList A vs r=componentList A vs s := by
  obtain ⟨xs,hp⟩ := h
  obtain ⟨rev,hr,_⟩ := hp.reverse_exists sym
  have hm (v : V) : v∈componentList A vs r ↔ v∈componentList A vs s := by
    simp only [componentList_mem]
    constructor
    · rintro ⟨ys,hy⟩;exact ⟨ys++xs,hy.append hp⟩
    · rintro ⟨ys,hy⟩;exact ⟨ys++rev,hy.append hr⟩
  unfold componentList
  cases hlen : vs.length with
  | zero =>
    have he := List.length_eq_zero_iff.mp hlen
    subst vs
    have := hp.source_mem
    contradiction
  | succ n =>
    unfold reachTo
    apply filter_eq_of_membership
    intro v hv
    have H:=hm v
    unfold componentList at H
    rw [hlen] at H
    exact H

theorem componentList_overlap (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs : List V) (r s v : V)
    (hr : v∈componentList A vs r) (hs : v∈componentList A vs s) :
    componentList A vs r=componentList A vs s := by
  obtain ⟨xs,hx⟩ := (componentList_mem A vs r v).mp hr
  obtain ⟨ys,hy⟩ := (componentList_mem A vs s v).mp hs
  obtain ⟨rev,hrev,_⟩ := hx.reverse_exists sym
  exact componentList_eq_of_reachable A sym vs r s ⟨rev++ys,hrev.append hy⟩

/-- Actual original-order connected components, duplicate component lists
removed. No guessed component IDs or unverified graph decomposition. -/
def components (A : V→V→Bool) (vs : List V) : List (List V) :=
  dedup (vs.map (componentList A vs))

theorem components_mem (A : V→V→Bool) (vs C : List V) :
    C∈components A vs ↔ ∃ r∈vs, C=componentList A vs r := by
  rw [components,dedup_mem,List.mem_map]
  exact ⟨fun ⟨r,hr,h⟩=>⟨r,hr,h.symm⟩,fun ⟨r,hr,h⟩=>⟨r,hr,h.symm⟩⟩

theorem components_correct (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs C : List V)
    (hc : C∈components A vs) : ∃ r,Component A vs C r := by
  obtain ⟨r,hr,rfl⟩ := (components_mem A vs C).mp hc
  exact ⟨r,componentList_correct A sym vs r hr⟩

theorem components_disjoint (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs C D : List V)
    (hC : C∈components A vs) (hD : D∈components A vs)
    (hne : C≠D) : ∀ v∈C,v∉D := by
  obtain ⟨r,_,rfl⟩ := (components_mem A vs C).mp hC
  obtain ⟨s,_,rfl⟩ := (components_mem A vs D).mp hD
  intro v hv hv'
  exact hne (componentList_overlap A sym vs r s v hv hv')

/-- Distinct recovered components have no graph edges between them. -/
theorem components_no_cross_edges (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs C D : List V)
    (hC : C∈components A vs) (hD : D∈components A vs)
    (hne : C≠D) : ∀ u∈C,∀ v∈D,A u v=false := by
  obtain ⟨r,hr,rfl⟩ := (components_mem A vs C).mp hC
  obtain ⟨s,hs,rfl⟩ := (components_mem A vs D).mp hD
  intro u hu v hv
  cases hEdge : A u v with
  | false => rfl
  | true =>
    obtain ⟨xs,hp⟩ := (componentList_mem A vs r u).mp hu
    obtain ⟨ys,hq⟩ := (componentList_mem A vs s v).mp hv
    obtain ⟨rev,hrev,_⟩ := hp.reverse_exists sym
    have hE : VPath A vs u v [v] := .cons u v hp.source_mem hEdge (.nil v hq.source_mem)
    exact False.elim (hne (componentList_eq_of_reachable A sym vs r s
      ⟨(rev++[v])++ys,(hrev.append hE).append hq⟩))

theorem components_flatten_mem (A : V→V→Bool) (vs : List V) (v : V) :
    v∈(components A vs).flatten ↔ v∈vs := by
  constructor
  · intro h
    obtain ⟨C,hC,hv⟩ := List.mem_flatten.mp h
    obtain ⟨r,_,rfl⟩ := (components_mem A vs C).mp hC
    obtain ⟨_,hp⟩ := (componentList_mem A vs r v).mp hv
    exact hp.source_mem
  · intro h
    exact List.mem_flatten.mpr ⟨componentList A vs v,
      (components_mem A vs _).mpr ⟨v,h,rfl⟩,
      (componentList_mem A vs v v).mpr ⟨[],.nil v h⟩⟩

omit [BEq V] [LawfulBEq V] in
theorem flatten_nodup_of_disjoint (CS : List (List V)) (hnd : CS.Nodup)
    (hn : ∀ C∈CS,C.Nodup)
    (hd : ∀ C∈CS,∀ D∈CS,C≠D→∀ v∈C,v∉D) :
    CS.flatten.Nodup := by
  induction CS with
  | nil => simp
  | cons C CS ih =>
    obtain ⟨hC,hCS⟩ := List.nodup_cons.mp hnd
    apply List.nodup_append.mpr
    refine ⟨hn C List.mem_cons_self,ih hCS
      (fun D hD=>hn D (List.mem_cons_of_mem _ hD))
      (fun D hD E hE he=>hd D (List.mem_cons_of_mem _ hD) E (List.mem_cons_of_mem _ hE) he),?_⟩
    intro u hu v hv he
    subst v
    obtain ⟨D,hD,hv⟩ := List.mem_flatten.mp hv
    exact hd C List.mem_cons_self D (List.mem_cons_of_mem _ hD)
      (fun h=>hC (h ▸ hD)) u hu hv

theorem components_flatten_nodup (A : V→V→Bool)
    (sym : ∀ u v,A u v=A v u) (vs : List V) (hn : vs.Nodup) :
    (components A vs).flatten.Nodup := by
  apply flatten_nodup_of_disjoint _ (dedup_nodup _)
  · intro C hC
    obtain ⟨r,_,rfl⟩ := (components_mem A vs C).mp hC
    exact componentList_nodup A vs r hn
  · intro C hC D hD
    exact components_disjoint A sym vs C D hC hD

#print axioms componentList_nodup
#print axioms componentList_eq_of_reachable
#print axioms componentList_overlap
#print axioms components_mem
#print axioms components_correct
#print axioms components_disjoint
#print axioms components_no_cross_edges
#print axioms components_flatten_mem
#print axioms components_flatten_nodup
end GraphDeletionBridge
