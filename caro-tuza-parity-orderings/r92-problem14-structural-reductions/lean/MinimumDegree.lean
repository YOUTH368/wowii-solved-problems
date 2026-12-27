/- SPDX-License-Identifier: MIT -/
import Problem14Reductions

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V : Type} [BEq V] [LawfulBEq V]

/-- A minimal counterexample under the same adjacency and side assignment.
All smaller induced vertex lists satisfying the hypothesis have a Type-A
order. (This assumption is only used as a reduction, not existence.) -/
def MinimalBad (A : V→V→Bool) (side : V→Bool) (vs : List V) : Prop :=
  vs.Nodup ∧ BipartiteBy A vs side ∧ IndependentEven A vs ∧ ¬TypeA A vs ∧
  ∀ keep : List V, keep.Nodup → keep⊆vs → keep.length<vs.length →
    BipartiteBy A keep side → IndependentEven A keep → TypeA A keep

theorem erase_append_perm (vs : List V) (v : V) (hv : v∈vs) :
    vs.Perm (vs.erase v++[v]) := by
  exact (List.perm_cons_erase hv).trans (by simpa using (List.perm_middle (a:=v) (l₁:=vs.erase v) (l₂:=[])).symm)

theorem minimal_not_isolate (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (side : V→Bool) (vs : List V) (h : MinimalBad A side vs) :
    ∀ v∈vs,0<degree A vs v := by
  obtain ⟨hn,hb,he,hnot,hmin⟩ := h
  intro v hv
  by_cases hd : degree A vs v=0
  · let keep:=vs.erase v
    have hp := erase_append_perm vs v hv
    have hsub : keep⊆vs := fun _ hu=>List.mem_of_mem_erase hu
    have hi : ∀ u∈keep,A v u=false := by
      intro u hu
      have hh := List.countP_eq_zero.mp hd u (hsub hu)
      cases h : A v u <;> simp_all
    have hs := isolate_safe A sym vs keep v hp hi he
    have hb' : BipartiteBy A keep side := fun u hu w hw h=>hb u (hsub hu) w (hsub hw) h
    have hlt : keep.length<vs.length := by
      have hlength := List.length_erase_of_mem hv
      have hpos := List.length_pos_of_mem hv
      change (vs.erase v).length<vs.length
      omega
    have hA := hmin keep (hn.erase v) hsub hlt hb' hs
    have hsplit := degree_split A vs keep [v] hp v
    exact False.elim (hnot (isolated_or_leaf_lift A vs keep v hp (by omega) hA))
  · omega

/-- A positive degree-one vertex has exactly one neighbor, using
the physical duplicate-free graph list, not an assumed singleton. -/
theorem degree_one_unique (A : V→V→Bool) (side : V→Bool) (vs : List V)
    (_hn : vs.Nodup) (hb : BipartiteBy A vs side) (v : V) (hv : v∈vs)
    (hd : degree A vs v=1) :
    ∃ n∈vs.erase v, ∀ u∈vs.erase v,A v u=true ↔ u=n := by
  have hlen : (vs.filter (A v)).length=1 := by rw [←List.countP_eq_length_filter]; exact hd
  cases he : vs.filter (A v) with
  | nil=>rw [he] at hlen;simp at hlen
  | cons n rest=>
    have hnil : rest=[] := by
      rw [he,List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    have hfilter : vs.filter (A v)=[n] := by rw [he,hnil]
    have hm : n∈vs.filter (A v) := by rw [hfilter]; simp
    obtain ⟨hnm,hA⟩ := List.mem_filter.mp hm
    have hne : n≠v := by
      intro h;subst n
      have hfalse := hb v hv v hv rfl
      rw [hfalse] at hA
      contradiction
    refine ⟨n,(List.mem_erase_of_ne hne).mpr hnm,?_⟩
    intro u hu
    constructor
    · intro hA'
      have hm' := List.mem_filter.mpr ⟨List.mem_of_mem_erase hu,hA'⟩
      rw [hfilter] at hm'; simpa using hm'
    · intro he';subst u;exact hA

/-- If every odd vertex has an even neighbor, no minimal bad graph
can have a leaf. This condition is precisely what saturated dangerous
sets supply in the parity-kernel reduction. -/
theorem minimal_degree_two_of_saturated (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (side : V→Bool) (vs : List V) (h : MinimalBad A side vs)
    (hsat : ∀ v∈vs,degree A vs v%2=1 →
      ∃ n∈vs, degree A vs n%2=0 ∧ A v n=true) :
    ∀ v∈vs,2≤degree A vs v := by
  have hpos := minimal_not_isolate A sym side vs h
  obtain ⟨hn,hb,he,hnot,hmin⟩ := h
  intro v hv
  by_cases hd : degree A vs v=1
  · obtain ⟨n,hnkeep,hunique⟩ := degree_one_unique A side vs hn hb v hv hd
    obtain ⟨u,hu,hue,hAdj⟩ := hsat v hv (by omega)
    have hne : u≠v := by intro eq;subst u;omega
    have hukeep : u∈vs.erase v := (List.mem_erase_of_ne hne).mpr hu
    have heq := (hunique u hukeep).mp hAdj
    subst u
    let keep:=vs.erase v
    have hp := erase_append_perm vs v hv
    have hsub : keep⊆vs := fun _ hu=>List.mem_of_mem_erase hu
    have he' := leaf_even_neighbor_safe A sym vs keep v n hp hnkeep hunique hue he
    have hb' : BipartiteBy A keep side := fun x hx y hy h=>hb x (hsub hx) y (hsub hy) h
    have hlt : keep.length<vs.length := by
      have hh := List.length_erase_of_mem hv
      have hh' := List.length_pos_of_mem hv
      change (vs.erase v).length<vs.length
      omega
    have ha := hmin keep (hn.erase v) hsub hlt hb' he'
    have hsplit := degree_split A vs keep [v] hp v
    exact False.elim (hnot (isolated_or_leaf_lift A vs keep v hp (by omega) ha))
  · have := hpos v hv; omega

#print axioms erase_append_perm
#print axioms minimal_not_isolate
#print axioms degree_one_unique
#print axioms minimal_degree_two_of_saturated
end Problem14
