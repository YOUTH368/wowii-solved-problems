/- SPDX-License-Identifier: MIT -/
import SymmetricSupportCapacity
import Mathlib.Data.List.Nodup

namespace CenteredDisconnected33
open Finset SymmetricSupportCapacity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev V := Fin 33
abbrev Edge := V×V
def H : Finset V := {1,2,5,6,10,13,15,16,17,18,20,23,27,28,31,32}
def Q1 : Finset V := {6,10,15,18,23,27}
def Q2 : Finset V := {1,6,15,18,27,32}
def labels : List ℕ := [6, 9, 5, 8, 14, 16, 11, 15]
def options : ℕ→List Edge
| 6 => [(1,28),(5,32),(10,16),(17,23)]
| 9 => [(1,10),(6,15),(18,27),(23,32)]
| 5 => [(1,6),(5,10),(10,15),(13,18),(15,20),(18,23),(23,28),(27,32)]
| 8 => [(2,10),(2,27),(5,13),(6,31),(10,18),(15,23),(20,28),(23,31)]
| 14 => [(1,15),(1,20),(2,16),(6,20),(13,27),(13,32),(17,31),(18,32)]
| 16 => [(1,17),(1,18),(2,18),(6,23),(10,27),(15,31),(15,32),(16,32)]
| 11 => [(1,23),(2,13),(5,16),(5,27),(6,17),(6,28),(10,32),(16,27),(17,28),(20,31)]
| 15 => [(1,16),(2,17),(2,20),(5,20),(5,23),(10,28),(13,28),(13,31),(16,31),(17,32)]
| _ => []

theorem opt6 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=6 → (a,b)∈options 6 := by decide

theorem opt9 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=9 → (a,b)∈options 9 := by decide

theorem opt5 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=5 → (a,b)∈options 5 := by decide

theorem opt8 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=8 → (a,b)∈options 8 := by decide

theorem opt14 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=14 → (a,b)∈options 14 := by decide

theorem opt16 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=16 → (a,b)∈options 16 := by decide

theorem opt11 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=11 → (a,b)∈options 11 := by decide

theorem opt15 : ∀ a b : V, a∈H → b∈H → a<b → dist 33 a b=15 → (a,b)∈options 15 := by decide

theorem options_complete (d : ℕ) (hd : d∈labels) (a b : V) (ha:a∈H) (hb:b∈H) (hab:a<b) (he:dist 33 a b=d) : (a,b)∈options d := by
  simp [labels] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact opt6 a b ha hb hab he
  · exact opt9 a b ha hb hab he
  · exact opt5 a b ha hb hab he
  · exact opt8 a b ha hb hab he
  · exact opt14 a b ha hb hab he
  · exact opt16 a b ha hb hab he
  · exact opt11 a b ha hb hab he
  · exact opt15 a b ha hb hab he

def search (used : Finset V) : List ℕ→List (List Edge)
| [] => [[]]
| d::ds => (options d).flatMap (fun e=>if e.1∉used ∧ e.2∉used then
    (search (insert e.1 (insert e.2 used)) ds).map (e::·) else [])

/-- Semantic matching list with prescribed length order and unused vertices;
its completeness does not rely on a solver or external search. -/
inductive Valid : Finset V→List ℕ→List Edge→Prop
| nil (U) : Valid U [] []
| cons (U : Finset V) (d : ℕ) (ds : List ℕ) (a b : V) (P : List Edge)
    (hd : d∈labels) (ha : a∈H) (hb : b∈H) (hab : a<b) (he : dist 33 a b=d)
    (hu : a∉U) (hv : b∉U) (hP : Valid (insert a (insert b U)) ds P) :
    Valid U (d::ds) ((a,b)::P)

theorem search_complete {U : Finset V} {ds : List ℕ} {P : List Edge} (h : Valid U ds P) : P∈search U ds := by
  induction h with
  | nil U => simp [search]
  | cons U d ds a b P hd ha hb hab he hu hv hP ih =>
    apply List.mem_flatMap.mpr
    refine ⟨(a,b),options_complete d hd a b ha hb hab he,?_⟩
    simpa [hu,hv] using ih

def verts (P : List Edge) : List V := P.flatMap (fun e=>[e.1,e.2])
def edgeLabels (P : List Edge) : List ℕ := P.map (fun e=>dist 33 e.1 e.2)

theorem valid_of_list (U : Finset V) (ds : List ℕ) (P : List Edge)
    (hmap : edgeLabels P=ds) (hDs : ∀ d∈ds,d∈labels)
    (hH : ∀ e∈P,e.1∈H ∧ e.2∈H ∧ e.1<e.2)
    (hn : (verts P).Nodup) (hU : ∀ x∈verts P,x∉U) : Valid U ds P := by
  induction P generalizing U ds with
  | nil =>
    have he : ds=[] := hmap.symm
    subst ds
    exact Valid.nil U
  | cons e P ih =>
    obtain ⟨a,b⟩ := e
    have hm : dist 33 a b :: edgeLabels P=ds := hmap
    subst ds
    have he := hH (a,b) List.mem_cons_self
    have hp : ([a,b]++verts P).Nodup := hn
    obtain ⟨_,hn',hdis⟩:=List.nodup_append'.mp hp
    have ha : a∉U := hU a (List.mem_append.mpr (Or.inl (by simp)))
    have hb : b∉U := hU b (List.mem_append.mpr (Or.inl (by simp)))
    refine Valid.cons U _ _ a b P (hDs _ List.mem_cons_self) he.1 he.2.1 he.2.2 rfl ha hb ?_
    apply ih (insert a (insert b U)) (edgeLabels P) rfl
    · intro d hd
      exact hDs d (List.mem_cons_of_mem _ hd)
    · intro e he
      exact hH e (List.mem_cons_of_mem _ he)
    · exact hn'
    · intro x hx hm
      simp only [mem_insert] at hm
      rcases hm with rfl|rfl|hm
      · exact List.disjoint_left.mp hdis (by simp) hx
      · exact List.disjoint_left.mp hdis (by simp) hx
      · exact hU x (List.mem_append.mpr (Or.inr hx)) hm

def preserves (Q : Finset V) (P : List Edge) : Bool := P.all (fun e=>decide (e.1∈Q ↔ e.2∈Q))

theorem h_centered : H=({1,2,3,4,7,10,12,13}:Finset ℕ).biUnion
  (fun s=>{(⟨(s*17)%33,Nat.mod_lt _ (by decide)⟩:V),⟨(33-(s*17)%33)%33,Nat.mod_lt _ (by decide)⟩}) := by decide

theorem cuts_proper : Q1⊆H ∧ Q2⊆H ∧ Q1.card=6 ∧ Q2.card=6 ∧ H.card=16 := by decide

def antipode (v : V) : V := ⟨(33-v.val)%33,Nat.mod_lt _ (by decide)⟩
theorem cuts_antipodal : (∀ x : V,x∈Q1 ↔ antipode x∈Q1) ∧ (∀ x : V,x∈Q2 ↔ antipode x∈Q2) := by decide

theorem exact_count : (search ∅ labels).length=8 := by decide

theorem every_checked_cut : (search ∅ labels).all (fun P=>preserves Q1 P || preserves Q2 P)=true := by decide

/-- Every valid centered rainbow matching listed in this fixed label order
has a nontrivial closed cut for both perfect matchings; hence no single
alternating cycle can realize this centered support. -/
theorem every_centered_cut (P : List Edge) (h : Valid ∅ labels P) :
    preserves Q1 P=true ∨ preserves Q2 P=true := by
  have hm := search_complete h
  exact Bool.or_eq_true_iff.mp (List.all_eq_true.mp every_checked_cut P hm)

theorem every_semantic_cut (P : List Edge) (hmap : edgeLabels P=labels)
    (hH : ∀ e∈P,e.1∈H ∧ e.2∈H ∧ e.1<e.2) (hn : (verts P).Nodup) :
    preserves Q1 P=true ∨ preserves Q2 P=true :=
  every_centered_cut P (valid_of_list ∅ labels P hmap (fun _ hd=>hd) hH hn (by simp))

#print axioms options_complete
#print axioms search_complete
#print axioms h_centered
#print axioms cuts_proper
#print axioms cuts_antipodal
#print axioms exact_count
#print axioms every_centered_cut
#print axioms valid_of_list
#print axioms every_semantic_cut
end CenteredDisconnected33
