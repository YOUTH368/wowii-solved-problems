/- SPDX-License-Identifier: MIT -/
import ComponentPartition
import ComponentOrderCost

namespace GraphDeletionBridge
open ComponentOrderCost
variable {V : Type} [BEq V] [LawfulBEq V]

def coverTags (S : List V) : List Vertex :=
  (List.range S.length).map Vertex.cover

def componentTags (CS : List (List V)) (j : Nat) : List Vertex :=
  (List.range (CS[j]?.getD []).length).map (Vertex.outside j)

def tags (S : List V) (CS : List (List V)) : List Vertex :=
  coverTags S ++ (List.range CS.length).flatMap (componentTags CS)

def decode (S : List V) (CS : List (List V)) : Vertex→Option V
  | .cover u=>S[u]?
  | .outside j u=>CS[j]?.bind (fun C=>C[u]?)

def optionAdj (A : V→V→Bool) : Option V→Option V→Bool
  | some u,some v=> A u v
  | _,_=>false

def coverAdj (A : V→V→Bool) (S : List V) (u v : Nat) : Bool :=
  optionAdj A S[u]? S[v]?

def crossAdj (A : V→V→Bool) (S : List V) (CS : List (List V)) (j u v : Nat) : Bool :=
  optionAdj A (decode S CS (.outside j u)) (decode S CS (.cover v))

def internalAdj (A : V→V→Bool) (S : List V) (CS : List (List V)) (j u v : Nat) : Bool :=
  optionAdj A (decode S CS (.outside j u)) (decode S CS (.outside j v))

omit [BEq V] [LawfulBEq V] in
theorem cover_tag_mem (S : List V) (CS : List (List V)) (u : Nat) :
    Vertex.cover u∈tags S CS ↔ u<S.length := by
  simp [tags,coverTags,componentTags,List.mem_flatMap,List.mem_map]

omit [BEq V] [LawfulBEq V] in
theorem outside_tag_mem (S : List V) (CS : List (List V)) (j u : Nat) :
    Vertex.outside j u∈tags S CS ↔ j<CS.length ∧ u<(CS[j]?.getD []).length := by
  simp [tags,coverTags,componentTags,List.mem_flatMap,List.mem_map]

omit [BEq V] [LawfulBEq V] in
theorem decode_some_mem_iff (S : List V) (CS : List (List V)) (v : Vertex) :
    v∈tags S CS ↔ ∃ x,decode S CS v=some x := by
  cases v with
  | cover u =>
    rw [cover_tag_mem,decode]
    constructor
    · intro h;exact ⟨S[u],List.getElem?_eq_getElem h⟩
    · rintro ⟨x,hx⟩;exact (List.getElem?_eq_some_iff.mp hx).1
  | outside j u =>
    rw [outside_tag_mem,decode]
    cases hj : CS[j]? with
    | none => simp
    | some C =>
      have hl := (List.getElem?_eq_some_iff.mp hj).1
      simp only [Option.getD_some,Option.bind_some,true_and,hl]
      constructor
      · intro h;exact ⟨C[u],List.getElem?_eq_getElem h⟩
      · rintro ⟨x,hx⟩;exact (List.getElem?_eq_some_iff.mp hx).1

omit [BEq V] [LawfulBEq V] in
theorem raw_mem_decode (S : List V) (CS : List (List V)) (x : V) :
    x∈S++CS.flatten ↔ ∃ tag∈tags S CS,decode S CS tag=some x := by
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hs|hC
    · obtain ⟨u,hu,he⟩ := List.mem_iff_getElem.mp hs
      exact ⟨.cover u,(cover_tag_mem S CS u).mpr hu,by simp [decode,List.getElem?_eq_getElem hu,he]⟩
    · obtain ⟨C,hC,hx⟩ := List.mem_flatten.mp hC
      obtain ⟨j,hj,hjC⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨u,hu,hux⟩ := List.mem_iff_getElem.mp hx
      have he : CS[j]?=some C := by rw [List.getElem?_eq_getElem hj,hjC]
      exact ⟨.outside j u,(outside_tag_mem S CS j u).mpr ⟨hj,by simpa [he] using hu⟩,
        by simp [decode,he,List.getElem?_eq_getElem hu,hux]⟩
  · rintro ⟨v,hv,he⟩
    cases v with
    | cover u =>
      obtain ⟨hu,hx⟩ := List.getElem?_eq_some_iff.mp he
      exact List.mem_append_left _ (hx ▸ List.getElem_mem hu)
    | outside j u =>
      change CS[j]?.bind (fun C=>C[u]?)=some x at he
      cases hj : CS[j]? with
      | none=>simp [hj] at he
      | some C=>
        rw [hj,Option.bind_some] at he
        obtain ⟨hj',hC⟩ := List.getElem?_eq_some_iff.mp hj
        obtain ⟨hu,hx⟩ := List.getElem?_eq_some_iff.mp he
        exact List.mem_append_right _ (List.mem_flatten.mpr
          ⟨C,hC ▸ List.getElem_mem hj',hx ▸ List.getElem_mem hu⟩)

/-- Exact encoding of adjacency on all valid tags, using no cross edges
between components of the actual induced survivor graph. -/
theorem tagged_adjacency_exact (A : V→V→Bool) (sym : ∀ u v,A u v=A v u)
    (S vs : List V) (v w : Vertex)
    (hv : v∈tags S (components A vs)) (hw : w∈tags S (components A vs)) :
    adj (coverAdj A S) (crossAdj A S (components A vs))
        (internalAdj A S (components A vs)) v w =
      optionAdj A (decode S (components A vs) v) (decode S (components A vs) w) := by
  cases v with
  | cover u=>
    cases w with
    | cover v=>rfl
    | outside j v=>
      change optionAdj A (decode S (components A vs) (.outside j v)) (decode S (components A vs) (.cover u)) = _
      cases h1 : decode S (components A vs) (.cover u) <;>
        cases h2 : decode S (components A vs) (.outside j v) <;> simp [optionAdj,sym]
  | outside i u=>
    cases w with
    | cover v=> rfl
    | outside j v=>
      by_cases h : i=j
      · subst j; simp [adj,internalAdj]
      · have hi := ((outside_tag_mem S (components A vs) i u).mp hv).1
        have hj := ((outside_tag_mem S (components A vs) j v).mp hw).1
        let CS := components A vs
        have hi' : i<CS.length := hi
        have hj' : j<CS.length := hj
        have hCi : CS[i]?=some CS[i] := List.getElem?_eq_getElem hi'
        have hCj : CS[j]?=some CS[j] := List.getElem?_eq_getElem hj'
        have hnon : CS[i]≠CS[j] := fun e=>h ((List.getElem_inj (dedup_nodup _)).mp e)
        obtain ⟨x,hx⟩ := (decode_some_mem_iff _ _ _).mp hv
        obtain ⟨y,hy⟩ := (decode_some_mem_iff _ _ _).mp hw
        have hxm : x∈CS[i] := by
          change (CS[i]?.bind (fun C=>C[u]?))=some x at hx
          rw [hCi,Option.bind_some] at hx
          obtain ⟨hu,hEq⟩ := List.getElem?_eq_some_iff.mp hx
          exact hEq ▸ List.getElem_mem hu
        have hym : y∈CS[j] := by
          change (CS[j]?.bind (fun C=>C[v]?))=some y at hy
          rw [hCj,Option.bind_some] at hy
          obtain ⟨hv,hEq⟩ := List.getElem?_eq_some_iff.mp hy
          exact hEq ▸ List.getElem_mem hv
        have he := components_no_cross_edges A sym vs CS[i] CS[j]
          (List.getElem_mem hi') (List.getElem_mem hj') hnon x hxm y hym
        have hbeq : (i==j)=false := by simp [h]
        simp only [adj,hbeq,Bool.false_and]
        rw [hx,hy]
        exact he.symm

#print axioms cover_tag_mem
#print axioms outside_tag_mem
#print axioms decode_some_mem_iff
#print axioms raw_mem_decode
#print axioms tagged_adjacency_exact
end GraphDeletionBridge
