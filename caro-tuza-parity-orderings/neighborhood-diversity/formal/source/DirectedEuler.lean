/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

set_option warningAsError true
set_option maxHeartbeats 0
namespace DirectedEuler

variable {V E : Type*} [DecidableEq V]
variable (src dst : E→V)

/-- A directed trail represented by an ordered list of edge occurrences.
Distinct occurrence identities are unnecessary: a permutation of the input
multiset preserves repetitions exactly. -/
def Follows : V → V → List E → Prop
  | s,t,[] => s=t
  | s,t,e::l => src e=s ∧ Follows (dst e) t l

omit [DecidableEq V] in
theorem follows_append {s u t : V} {p q : List E}
    (hp : Follows src dst s u p) (hq : Follows src dst u t q) :
    Follows src dst s t (p++q) := by
  induction p generalizing s with
  | nil =>
    change s=u at hp
    simpa [hp] using hq
  | cons e p ih =>
    exact ⟨hp.1,ih hp.2⟩

omit [DecidableEq V] in
theorem follows_append_split {s t : V} {p q : List E}
    (h : Follows src dst s t (p++q)) :
    ∃ u,Follows src dst s u p ∧ Follows src dst u t q := by
  induction p generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons e p ih =>
    obtain ⟨u,hu,hq⟩ := ih h.2
    exact ⟨u,⟨h.1,hu⟩,hq⟩

def imbalance (l : List E) (v : V) : ℤ :=
  ((l.map src).count v : ℤ) - ((l.map dst).count v : ℤ)

def required (s t v : V) : ℤ := (if s=v then 1 else 0) - (if t=v then 1 else 0)

theorem imbalance_append (p q : List E) (v : V) :
    imbalance src dst (p++q) v = imbalance src dst p v+imbalance src dst q v := by
  simp [imbalance,List.map_append,List.count_append]
  omega

theorem imbalance_perm {p q : List E} (h : p.Perm q) (v : V) :
    imbalance src dst p v = imbalance src dst q v := by
  unfold imbalance
  rw [(h.map src).count_eq v,(h.map dst).count_eq v]

theorem follows_imbalance {s t : V} {p : List E} (h : Follows src dst s t p) :
    ∀ v,imbalance src dst p v=required s t v := by
  induction p generalizing s with
  | nil =>
    change s=t at h
    subst t
    intro v
    simp [imbalance,required]
  | cons e p ih =>
    intro v
    have hs := h.1
    have hp := ih h.2 v
    unfold imbalance required at hp ⊢
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    rw [hs]
    by_cases h₁ : s=v <;> by_cases h₂ : dst e=v <;> simp_all <;> omega

/-- A list of used occurrences and a remainder, maximal by used length. -/
structure MaxTrail (s : V) (edges : List E) where
  finish : V
  used : List E
  rest : List E
  perm : (used++rest).Perm edges
  follows : Follows src dst s finish used
  maximal : ∀ u p r, (p++r).Perm edges → Follows src dst s u p → p.length≤used.length

omit [DecidableEq V] in
open Classical in
theorem exists_maxTrail (s : V) (edges : List E) :
    Nonempty (MaxTrail src dst s edges) := by
  let P (k : ℕ) : Prop := ∃ u p r, (p++r).Perm edges ∧
    Follows src dst s u p ∧ p.length=k
  have h0 : P 0 := ⟨s,[],edges,List.Perm.refl _,rfl,rfl⟩
  let m := Nat.findGreatest P edges.length
  have hm : P m := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨u,p,r,hpr,hf,hl⟩ := hm
  refine ⟨⟨u,p,r,hpr,hf,?_⟩⟩
  intro v p' r' hpr' hf'
  have he := hpr'.length_eq
  rw [List.length_append] at he
  have hle : p'.length≤edges.length := by omega
  rw [hl]
  exact Nat.le_findGreatest hle ⟨v,p',r',hpr',hf',rfl⟩

omit [DecidableEq V] in
/-- No remaining edge can start at a maximal trail's endpoint. -/
theorem maxTrail_no_out {s : V} {edges : List E} (m : MaxTrail src dst s edges) :
    ∀ e∈m.rest,src e≠m.finish := by
  intro e he hs
  obtain ⟨a,b,hR,_⟩ := List.eq_append_cons_of_mem he
  have hP : (e::(a++b)).Perm m.rest := by
    rw [hR]
    exact List.perm_middle.symm
  have hp : ((m.used++[e])++(a++b)).Perm edges := by
    have h := (hP.append_left m.used).trans m.perm
    simpa only [List.append_assoc,List.singleton_append] using h
  have hf : Follows src dst s (dst e) (m.used++[e]) :=
    follows_append src dst m.follows ⟨hs,rfl⟩
  have hlen := m.maximal _ _ _ hp hf
  simp at hlen
  omega

theorem maxTrail_endpoint {s t : V} {edges : List E} (m : MaxTrail src dst s edges)
    (hflow : ∀ v,imbalance src dst edges v=required s t v) : m.finish=t := by
  by_contra hne
  have hP := imbalance_perm src dst m.perm m.finish
  rw [imbalance_append,hflow,follows_imbalance src dst m.follows] at hP
  have hcount : (m.rest.map src).count m.finish=0 := by
    apply List.count_eq_zero.mpr
    intro hmem
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hmem
    exact maxTrail_no_out src dst m e he heq
  unfold imbalance at hP
  rw [hcount] at hP
  simp [required,Ne.symm hne] at hP
  omega

theorem maxTrail_rest_balanced {s t : V} {edges : List E}
    (m : MaxTrail src dst s edges)
    (hflow : ∀ v,imbalance src dst edges v=required s t v) :
    ∀ v,imbalance src dst m.rest v=0 := by
  have ht := maxTrail_endpoint src dst m hflow
  intro v
  have hP := imbalance_perm src dst m.perm v
  rw [imbalance_append,hflow,follows_imbalance src dst m.follows,ht] at hP
  omega

/-- A balanced list with some outgoing occurrence at v contains a nonempty
closed trail at v, and a complementary occurrence multiset. -/
theorem balanced_closed_nonempty (v : V) (edges : List E)
    (hbal : ∀ u,imbalance src dst edges u=0)
    (hout : ∃ e∈edges,src e=v) :
    ∃ p r,(p++r).Perm edges ∧ Follows src dst v v p ∧ 0<p.length := by
  obtain ⟨m⟩ := exists_maxTrail src dst v edges
  have ht := maxTrail_endpoint src dst m (t:=v) (by simpa [required] using hbal)
  refine ⟨m.used,m.rest,m.perm,by simpa only [ht] using m.follows,?_⟩
  obtain ⟨e,he,hs⟩ := hout
  obtain ⟨a,b,hR,_⟩ := List.eq_append_cons_of_mem he
  have hp : ([e]++(a++b)).Perm edges := by
    rw [hR]
    simpa using (List.perm_middle.symm : (e::(a++b)).Perm (a++e::b))
  have hf : Follows src dst v (dst e) [e] := ⟨hs,rfl⟩
  have hlen := m.maximal _ _ _ hp hf
  simp at hlen
  omega

/-- A vertex lying at a splittable point of the trail. -/
def visited (s t : V) (p : List E) (v : V) : Prop :=
  ∃ a b,p=a++b ∧ Follows src dst s v a ∧ Follows src dst v t b

omit [DecidableEq V] in
theorem visited_start {s t : V} {p : List E} (h : Follows src dst s t p) :
    visited src dst s t p s := ⟨[],p,rfl,rfl,h⟩

omit [DecidableEq V] in
theorem visited_edge {s t : V} {p : List E} (h : Follows src dst s t p)
    (e : E) (he : e∈p) :
    visited src dst s t p (src e) ∧ visited src dst s t p (dst e) := by
  obtain ⟨a,b,rfl,_⟩ := List.eq_append_cons_of_mem he
  obtain ⟨u,ha,hb⟩ := follows_append_split src dst h
  have hs := hb.1
  subst u
  constructor
  · exact ⟨a,e::b,rfl,ha,hb⟩
  · refine ⟨a++[e],b,by simp [List.append_assoc],?_,hb.2⟩
    exact follows_append src dst ha ⟨rfl,rfl⟩

/-- Algebraic weak connectivity of the active edge support from s:
every set containing s and closed under crossing either direction of an
edge contains both endpoints of every edge occurrence. Isolated vertices
not appearing in the list impose no condition. -/
def supportConnected (edges : List E) (s : V) : Prop :=
  ∀ A : V→Prop,A s →
    (∀ e∈edges,A (src e)↔A (dst e)) →
    ∀ e∈edges,A (src e)∧A (dst e)

theorem maxTrail_rest_no_visited_src {s t : V} {edges : List E}
    (m : MaxTrail src dst s edges) (hflow : ∀ v,imbalance src dst edges v=required s t v) :
    ∀ e∈m.rest,¬visited src dst s m.finish m.used (src e) := by
  intro e he hv
  obtain ⟨a,b,hused,ha,hb⟩ := hv
  obtain ⟨c,r,hR,hc,hpositive⟩ := balanced_closed_nonempty src dst (src e) m.rest
    (maxTrail_rest_balanced src dst m hflow) ⟨e,he,rfl⟩
  have hP : ((a++c++b)++r).Perm edges := by
    have hswap : (c++b).Perm (b++c) := List.perm_append_comm
    have hp : ((a++c++b)++r).Perm ((a++b)++(c++r)) := by
      simpa only [List.append_assoc] using ((hswap.append_left a).append_right r)
    exact hp.trans (((hR.append_left (a++b))).trans (by simpa only [hused] using m.perm))
  have hf : Follows src dst s m.finish (a++c++b) :=
    follows_append src dst (follows_append src dst ha hc) hb
  have hmax := m.maximal _ _ _ hP hf
  rw [hused,List.length_append,List.length_append,List.length_append] at hmax
  omega

theorem maxTrail_rest_no_visited_dst {s t : V} {edges : List E}
    (m : MaxTrail src dst s edges) (hflow : ∀ v,imbalance src dst edges v=required s t v) :
    ∀ e∈m.rest,¬visited src dst s m.finish m.used (dst e) := by
  intro e he hv
  have hin : 0<(m.rest.map dst).count (dst e) := List.count_pos_iff.mpr
    (List.mem_map.mpr ⟨e,he,rfl⟩)
  have hbal := maxTrail_rest_balanced src dst m hflow (dst e)
  unfold imbalance at hbal
  have hout : 0<(m.rest.map src).count (dst e) := by omega
  obtain ⟨e',he',heq⟩ := List.mem_map.mp (List.count_pos_iff.mp hout)
  exact maxTrail_rest_no_visited_src src dst m hflow e' he' (heq.symm ▸ hv)

/-- Directed Euler trail theorem for an arbitrary finite multiset of directed
edge occurrences, expressed with weak active-support connectivity and the
usual endpoint flow balances. No graph-specific Euler theorem is assumed. -/
theorem directed_euler_trail (s t : V) (edges : List E)
    (hflow : ∀ v,imbalance src dst edges v=required s t v)
    (hconn : supportConnected src dst edges s) :
    ∃ p,p.Perm edges ∧ Follows src dst s t p := by
  obtain ⟨m⟩ := exists_maxTrail src dst s edges
  have ht := maxTrail_endpoint src dst m hflow
  have hR : m.rest=[] := by
    by_contra hn
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
    have hAstart := visited_start src dst m.follows
    have hclose : ∀ e∈edges,visited src dst s m.finish m.used (src e) ↔
        visited src dst s m.finish m.used (dst e) := by
      intro e' he'
      rcases List.mem_append.mp (m.perm.mem_iff.mpr he') with hp|hr
      · obtain ⟨h₁,h₂⟩ := visited_edge src dst m.follows e' hp
        exact ⟨fun _=>h₂,fun _=>h₁⟩
      · have h₁ := maxTrail_rest_no_visited_src src dst m hflow e' hr
        have h₂ := maxTrail_rest_no_visited_dst src dst m hflow e' hr
        exact ⟨fun h=>(h₁ h).elim,fun h=>(h₂ h).elim⟩
    have he' : e∈edges := m.perm.mem_iff.mp (List.mem_append.mpr (Or.inr he))
    have hv := (hconn _ hAstart hclose e he').1
    exact maxTrail_rest_no_visited_src src dst m hflow e he hv
  refine ⟨m.used,?_,by simpa only [ht] using m.follows⟩
  simpa [hR] using m.perm

#print axioms follows_append
#print axioms follows_append_split
#print axioms follows_imbalance
#print axioms exists_maxTrail
#print axioms maxTrail_endpoint
#print axioms balanced_closed_nonempty
#print axioms directed_euler_trail
end DirectedEuler
