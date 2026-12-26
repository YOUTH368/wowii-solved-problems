/- SPDX-License-Identifier: MIT -/
import MultipartiteTypeBWord
set_option warningAsError true
namespace MultipartiteParity

/-- A permutation of the label multiset lifts to a permutation of the
actual distinct vertices, even if the labelling is not injective. -/
theorem lift_label_perm {V : Type*} (f : V→ℕ) (w : List ℕ) (l : List V)
    (h : (l.map f).Perm w) : ∃ z : List V, z.Perm l ∧ z.map f=w := by
  induction w generalizing l with
  | nil =>
    have hl : l=[] := by
      have hh := h.length_eq
      simp at hh
      exact hh
    subst l
    exact ⟨[],List.Perm.nil,rfl⟩
  | cons i w ih =>
    have hi : i∈l.map f := h.mem_iff.mpr (by simp)
    obtain ⟨v,hv,hvi⟩ := List.mem_map.mp hi
    obtain ⟨l₁,l₂,hSplit,_⟩ := List.eq_append_cons_of_mem hv
    subst l
    have hP : (v::(l₁++l₂)).Perm (l₁++v::l₂) := List.perm_middle.symm
    have hM := (hP.map f).trans h
    simp only [List.map_cons,hvi] at hM
    obtain ⟨z,hz,hm⟩ := ih _ hM.cons_inv
    exact ⟨v::z,(hz.cons v).trans hP,by simp [hvi,hm]⟩

/-- Words with identical prescribed part counts are permutations. -/
theorem realizes_perm {s w z : List ℕ} (hw : Realizes s w) (hz : Realizes s z) : w.Perm z :=
  List.perm_iff_count.mpr (fun i=>(hw.2 i).trans (hz.2 i).symm)

/-- Any realized label word can be implemented by an ordering of the same
finite labelled vertex list. A duplicate-free complete enumeration remains
so under the permutation. -/
theorem realize_vertex_order {V : Type*} (f : V→ℕ) (base : List V) (s w : List ℕ)
    (hbase : Realizes s (base.map f)) (hw : Realizes s w) :
    ∃ l : List V, l.Perm base ∧ l.map f=w :=
  lift_label_perm f w base (realizes_perm hbase hw)

/-- Count actual neighbors in the remaining reverse-order tail. When the
vertex list is duplicate-free this is the induced predecessor degree. -/
def actualDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (l : List V) : ℕ := l.countP (fun w=>decide (G.Adj v w))

def actualCost {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V→ℕ
  | [] => 0
  | v::l => actualCost G l + bad (actualDegree G v l)

/-- Type-B exception is exactly no actual neighbor among previously deleted
vertices (later in the forward order). -/
def actualB {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (seen : List V) : List V→Prop
  | [] => True
  | v::l => (bad (actualDegree G v l)=0 ∨ ∀ w∈seen,¬G.Adj v w) ∧ actualB G (v::seen) l

section Transfer
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℕ)
-- This is the precise complete multipartite graph adjacency hypothesis.
variable (hAdj : ∀ v w, G.Adj v w ↔ f v≠f w)
include hAdj

theorem actualDegree_eq_wordDegree (v : V) (l : List V) :
    actualDegree G v l=wordDegree (f v) (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hc : (l.map f).count (f v) ≤ l.length := by
      simpa only [List.length_map] using (List.count_le_length (a:=f v) (l:=l.map f))
    unfold actualDegree wordDegree at ih ⊢
    simp only [List.countP_cons,List.map_cons,List.length_cons,List.count_cons,beq_iff_eq,List.length_map] at ih ⊢
    by_cases h : f x=f v
    · have hN : ¬G.Adj v x := fun hG=>(hAdj v x).mp hG h.symm
      simp only [hN,decide_false,Bool.false_eq_true,if_false,h,if_true,Nat.add_zero]
      omega
    · have hG : G.Adj v x := (hAdj v x).mpr (Ne.symm h)
      simp only [hG,decide_true,if_true,h,if_false,Nat.add_zero]
      omega

theorem actualCost_eq_wordCost (l : List V) : actualCost G l=wordCost (l.map f) := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [actualCost,List.map_cons,wordCost,ih,actualDegree_eq_wordDegree G f hAdj]

theorem actualB_iff_BWord (l seen : List V) : actualB G seen l ↔ BWord (seen.map f) (l.map f) := by
  induction l generalizing seen with
  | nil => rfl
  | cons v l ih =>
    simp only [actualB,List.map_cons,BWord,actualDegree_eq_wordDegree G f hAdj,ih]
    constructor
    · rintro ⟨h,hRest⟩
      refine ⟨h.imp_right ?_,hRest⟩
      intro hs i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      by_contra hn
      exact hs x hx ((hAdj v x).mpr (Ne.symm hn))
    · rintro ⟨h,hRest⟩
      refine ⟨h.imp_right ?_,hRest⟩
      intro hs x hx hadj
      exact (hAdj v x).mp hadj (hs _ (List.mem_map.mpr ⟨x,hx,rfl⟩)).symm

/-- Exact Type-A violation optimum over permutations of the actual vertex
enumeration. When `base` is a complete duplicate-free vertex enumeration,
this is exactly the usual graph vertex ordering problem. -/
theorem general_complete_multipartite_min_violations (base : List V) (s : List ℕ)
    (hbase : Realizes s (base.map f)) :
    (∃ l : List V, l.Perm base ∧ actualCost G l=potential s) ∧
      (∀ l : List V, l.Perm base→potential s ≤ actualCost G l) := by
  obtain ⟨⟨w,hw,hcost⟩,hlow⟩ := exact_min_word_violations s
  obtain ⟨l,hP,hm⟩ := realize_vertex_order f base s w hbase hw
  refine ⟨⟨l,hP,by rw [actualCost_eq_wordCost G f hAdj,hm,hcost]⟩,?_⟩
  intro z hz
  have hP' := hz.map f
  have hReal : Realizes s (z.map f) :=
    ⟨hP'.length_eq.trans hbase.1,fun i=>(hP'.count_eq i).trans (hbase.2 i)⟩
  rw [actualCost_eq_wordCost G f hAdj]
  exact hlow _ hReal

/-- Exact Type-A criterion for the genuine finite vertex permutations. -/
theorem general_complete_multipartite_typeA (base : List V) (s : List ℕ)
    (hbase : Realizes s (base.map f)) :
    (∃ l : List V, l.Perm base ∧ actualCost G l=0) ↔
      activeParts s ≤ 1 ∨ oddParts s=1 ∨ oddParts s=2 := by
  obtain ⟨⟨l,hP,hC⟩,hLower⟩ := general_complete_multipartite_min_violations G f hAdj base s hbase
  constructor
  · rintro ⟨z,hz,hz0⟩
    have hPot := hLower z hz
    rw [hz0] at hPot
    unfold potential at hPot
    split_ifs at hPot <;> omega
  · intro h
    have hPot : potential s=0 := by unfold potential; split_ifs <;> omega
    exact ⟨l,hP,hC.trans hPot⟩

/-- Exact Type-B criterion for the genuine finite vertex permutations,
with the literal no-later-neighbor exception. -/
theorem general_complete_multipartite_typeB (base : List V) (s : List ℕ)
    (hbase : Realizes s (base.map f)) :
    (∃ l : List V, l.Perm base ∧ actualB G [] l) ↔ oddParts s ≤ 3 := by
  rw [←actual_word_typeB_classification s]
  constructor
  · rintro ⟨l,hP,hB⟩
    have hP' := hP.map f
    have hReal : Realizes s (l.map f) :=
      ⟨hP'.length_eq.trans hbase.1,fun i=>(hP'.count_eq i).trans (hbase.2 i)⟩
    exact ⟨l.map f,hReal,(actualB_iff_BWord G f hAdj l []).mp hB⟩
  · rintro ⟨w,hw,hB⟩
    obtain ⟨l,hP,hm⟩ := realize_vertex_order f base s w hbase hw
    refine ⟨l,hP,(actualB_iff_BWord G f hAdj l []).mpr ?_⟩
    simpa [hm] using hB
end Transfer

#print axioms lift_label_perm
#print axioms realize_vertex_order
#print axioms actualDegree_eq_wordDegree
#print axioms actualCost_eq_wordCost
#print axioms actualB_iff_BWord
#print axioms general_complete_multipartite_min_violations
#print axioms general_complete_multipartite_typeA
#print axioms general_complete_multipartite_typeB
end MultipartiteParity
