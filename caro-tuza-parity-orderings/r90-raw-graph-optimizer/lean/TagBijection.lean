/- SPDX-License-Identifier: MIT -/
import TaggedLayout

namespace GraphDeletionBridge
open ComponentOrderCost
variable {V : Type}

theorem component_tags_nodup (CS : List (List V)) (j : Nat) :
    (componentTags CS j).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).map _ (fun a b h he=>h (Vertex.outside.inj he).2)

theorem tags_nodup (S : List V) (CS : List (List V)) : (tags S CS).Nodup := by
  unfold tags
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).map _ (fun a b h he=>h (Vertex.cover.inj he))
  · have hN : (List.range CS.length).Nodup := List.nodup_range
    have hn (js : List Nat) (h : js.Nodup) : (js.flatMap (componentTags CS)).Nodup := by
      induction js with
      | nil=>simp
      | cons j js ih=>
        obtain ⟨hj,hjs⟩ := List.nodup_cons.mp h
        apply List.nodup_append.mpr
        refine ⟨component_tags_nodup CS j,ih hjs,?_⟩
        intro u hu v hv he
        subst v
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hv
        obtain ⟨b,_,he⟩ := List.mem_map.mp hm
        exact hj ((Vertex.outside.inj he).1 ▸ hi)
    exact hn _ hN
  · intro a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb'
    intro h;contradiction

theorem flatten_component_nodup (CS : List (List V)) (hn : CS.flatten.Nodup)
    (C : List V) (hC : C∈CS) : C.Nodup := by
  induction CS with
  | nil=>contradiction
  | cons D DS ih =>
    have h := List.nodup_append.mp hn
    rcases List.mem_cons.mp hC with rfl|hC
    · exact h.1
    · exact ih h.2.1 hC

theorem flatten_component_disjoint {CS : List (List V)} (hn : CS.flatten.Nodup)
    (i j : Nat) (hi : i<CS.length) (hj : j<CS.length) (hne : i≠j)
    (x : V) (hxi : x∈CS[i]) (hxj : x∈CS[j]) : False := by
  induction CS generalizing i j with
  | nil=>simp at hi
  | cons C CS ih =>
    have h := List.nodup_append.mp hn
    simp only [List.length_cons] at hi hj
    cases i <;> cases j
    · exact hne rfl
    · exact h.2.2 x hxi x (List.mem_flatten.mpr ⟨CS[_],List.getElem_mem (by omega),hxj⟩) rfl
    · exact h.2.2 x hxj x (List.mem_flatten.mpr ⟨CS[_],List.getElem_mem (by omega),hxi⟩) rfl
    · exact ih h.2.1 _ _ (by omega) (by omega) (by omega) hxi hxj

/-- Raw physical vertices have unique valid tags when the cover and
flattened outside components form a disjoint partition. -/
theorem decode_injective (S : List V) (CS : List (List V))
    (hn : (S++CS.flatten).Nodup) (v w : Vertex)
    (hv : v∈tags S CS) (hw : w∈tags S CS)
    (h : decode S CS v=decode S CS w) : v=w := by
  obtain ⟨hS,hCS,hdis⟩ := List.nodup_append.mp hn
  cases v with
  | cover u =>
    have hu := (cover_tag_mem S CS u).mp hv
    have hdu : decode S CS (.cover u)=some S[u] := List.getElem?_eq_getElem hu
    cases w with
    | cover v=>
      have hv' := (cover_tag_mem S CS v).mp hw
      have hdv : decode S CS (.cover v)=some S[v] := List.getElem?_eq_getElem hv'
      rw [hdu,hdv] at h
      have he := (List.getElem_inj hS).mp (Option.some.inj h)
      exact congrArg Vertex.cover he
    | outside j v=>
      have hj := ((outside_tag_mem S CS j v).mp hw).1
      have hCv : CS[j]?=some CS[j] := List.getElem?_eq_getElem hj
      have hv' : v<CS[j].length := by
        have H:=((outside_tag_mem S CS j v).mp hw).2
        simpa [hCv] using H
      have hdv : decode S CS (.outside j v)=some CS[j][v] := by simp [decode,hCv,List.getElem?_eq_getElem hv']
      rw [hdu,hdv] at h
      exact False.elim (hdis S[u] (List.getElem_mem hu) CS[j][v]
        (List.mem_flatten.mpr ⟨CS[j],List.getElem_mem hj,List.getElem_mem hv'⟩) (Option.some.inj h))
  | outside i u=>
    have hi := ((outside_tag_mem S CS i u).mp hv).1
    have hCi : CS[i]?=some CS[i] := List.getElem?_eq_getElem hi
    have hu : u<CS[i].length := by
      have H:=((outside_tag_mem S CS i u).mp hv).2
      simpa [hCi] using H
    have hdu : decode S CS (.outside i u)=some CS[i][u] := by simp [decode,hCi,List.getElem?_eq_getElem hu]
    cases w with
    | cover v=>
      have hv' := (cover_tag_mem S CS v).mp hw
      have hdv : decode S CS (.cover v)=some S[v] := List.getElem?_eq_getElem hv'
      rw [hdu,hdv] at h
      exact False.elim (hdis S[v] (List.getElem_mem hv') CS[i][u]
        (List.mem_flatten.mpr ⟨CS[i],List.getElem_mem hi,List.getElem_mem hu⟩) (Option.some.inj h).symm)
    | outside j v=>
      have hj := ((outside_tag_mem S CS j v).mp hw).1
      have hCj : CS[j]?=some CS[j] := List.getElem?_eq_getElem hj
      have hv' : v<CS[j].length := by
        have H:=((outside_tag_mem S CS j v).mp hw).2
        simpa [hCj] using H
      have hdv : decode S CS (.outside j v)=some CS[j][v] := by simp [decode,hCj,List.getElem?_eq_getElem hv']
      rw [hdu,hdv] at h
      have he := Option.some.inj h
      by_cases hij : i=j
      · subst j
        have hN := flatten_component_nodup CS hCS CS[i] (List.getElem_mem hi)
        exact congrArg (Vertex.outside i) ((List.getElem_inj hN).mp he)
      · exact False.elim (flatten_component_disjoint hCS i j hi hj hij CS[i][u]
          (List.getElem_mem hu) (he ▸ List.getElem_mem hv'))

#print axioms tags_nodup
#print axioms flatten_component_nodup
#print axioms flatten_component_disjoint
#print axioms decode_injective
end GraphDeletionBridge
