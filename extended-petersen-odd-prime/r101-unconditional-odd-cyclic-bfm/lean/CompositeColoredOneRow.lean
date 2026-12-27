/- SPDX-License-Identifier: MIT -/
import CompositeColoredGrid
import CompositeOddUniversalOneUnit

namespace CompositeColoredOneRow
open Finset EPGOrbit CompositeColoredGrid CompositeTwistBase CompositeTwistBaseCover

def colVal (m : ℕ) (v : Vertex 1 m) : ZMod m := v.2.val

def vertexOf (m : ℕ) [NeZero m] (z : ZMod m) : Vertex 1 m :=
  (0,⟨z.val,z.val_lt⟩)

theorem colVal_vertex (m : ℕ) [NeZero m] (z : ZMod m) : colVal m (vertexOf m z)=z :=
  ZMod.natCast_zmod_val z

theorem colVal_injective (m : ℕ) [NeZero m] : Function.Injective (colVal m) := by
  intro x y he
  have hv := congrArg ZMod.val he
  change ((x.2.val:ℕ):ZMod m).val=((y.2.val:ℕ):ZMod m).val at hv
  rw [ZMod.val_natCast_of_lt x.2.isLt,ZMod.val_natCast_of_lt y.2.isLt] at hv
  exact Prod.ext (Subsingleton.elim _ _) (Fin.ext hv)

theorem vertexOf_bijective (m : ℕ) [NeZero m] : Function.Bijective (vertexOf m) := by
  constructor
  · intro x y he
    simpa only [colVal_vertex] using congrArg (colVal m) he
  · intro v
    refine ⟨colVal m v,?_⟩
    apply colVal_injective
    exact colVal_vertex m _

def dir {m : ℕ} (c : Fin m) (b : Bool) : ZMod m := if b then (c.val:ℕ) else 1

theorem mapped_tag {m : ℕ} [NeZero m] (c : Fin m) (e : Tag 1 m) :
    Sym2.map (colVal m) (edgeRep c e)=orbitEdge (dir c e.1) (colVal m e.2) := by
  rcases e with ⟨b,v⟩
  cases b
  · unfold edgeRep
    rw [Sym2.map_mk,step_column,orbitEdge]
    congr 1
    change (((v.2.val+1)%m:ℕ):ZMod m)=(v.2.val:ZMod m)+1
    rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_one]
  · unfold edgeRep
    rw [Sym2.map_mk,step_wrap c v (by have := v.1.isLt; omega),orbitEdge]
    congr 1
    change (((v.2.val+c.val)%m:ℕ):ZMod m)=(v.2.val:ZMod m)+(c.val:ZMod m)
    rw [ZMod.natCast_mod,Nat.cast_add]

theorem tag_cover {m : ℕ} [NeZero m] (c : Fin m) (e : Sym2 (ZMod m)) :
    e∈edgeCover {((c.val:ℕ):ZMod m),1} ↔
      ∃ t : Tag 1 m,Sym2.map (colVal m) (edgeRep c t)=e := by
  constructor
  · intro he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    obtain ⟨z,_,hz⟩ := mem_image.mp he
    rcases mem_insert.mp ha with rfl|ha
    · refine ⟨(true,vertexOf m z),?_⟩
      simpa [mapped_tag,dir,colVal_vertex] using hz
    · have ha' := mem_singleton.mp ha
      subst a
      refine ⟨(false,vertexOf m z),?_⟩
      simpa [mapped_tag,dir,colVal_vertex] using hz
  · rintro ⟨t,rfl⟩
    rw [mapped_tag]
    apply mem_biUnion.mpr
    refine ⟨dir c t.1,?_,mem_image.mpr ⟨colVal m t.2,mem_univ _,rfl⟩⟩
    rcases t with ⟨b,v⟩
    cases b <;> simp [dir]

theorem mapped_tag_injective {m : ℕ} [NeZero m] (c : Fin m)
    (hno : NoOpposite ({((c.val:ℕ):ZMod m),1}:Finset (ZMod m)))
    (hne : (c.val:ZMod m) ≠ 1) :
    Function.Injective (fun t : Tag 1 m=>Sym2.map (colVal m) (edgeRep c t)) := by
  rintro ⟨b,v⟩ ⟨d,w⟩ he
  simp only [mapped_tag] at he
  have hb : dir c b∈({(c.val:ZMod m),1}:Finset (ZMod m)) := by cases b <;> simp [dir]
  have hd : dir c d∈({(c.val:ZMod m),1}:Finset (ZMod m)) := by cases d <;> simp [dir]
  rcases (orbitEdge_eq_iff _ _ _ _).mp he with h|h
  · have hbd : b=d := by cases b <;> cases d <;> simp_all [dir]
    exact Prod.ext hbd (colVal_injective m h.1)
  · exact False.elim (hno _ hb (by rw [h.2,neg_neg]; exact hd))

def finArg (m : ℕ) (i : Fin (1*m)) : ZMod m := i.val

theorem finArg_bijective (m : ℕ) [NeZero m] : Function.Bijective (finArg m) := by
  constructor
  · intro i j he
    apply Fin.ext
    have hv := congrArg ZMod.val he
    simpa [finArg,ZMod.val_natCast_of_lt (show i.val < m by simpa using i.isLt),
      ZMod.val_natCast_of_lt (show j.val < m by simpa using j.isLt)] using hv
  · intro z
    refine ⟨⟨z.val,by simpa using z.val_lt⟩,?_⟩
    exact ZMod.natCast_zmod_val z

theorem finArg_next (m : ℕ) [NeZero m] (i : Fin (1*m)) :
    finArg m (nextIndex i)=finArg m i+1 := by
  unfold finArg nextIndex
  simp [ZMod.natCast_mod,Nat.cast_add]

theorem base_cycle_edge_inj {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (C : ZMod m→ZMod m) (hc : Function.Injective C) :
    Function.Injective (fun z=>s(C z,C (z+1))) := by
  intro x y he
  rcases Sym2.eq_iff.mp he with h|h
  · exact hc h.1
  · have h1 := hc h.1
    have h2 := hc h.2
    have hz : (2:ZMod m)=0 := by linear_combination h2-h1
    exact False.elim (CompositeGeneralTwistPair.twist_two_ne_zero m hm hz)

noncomputable def makeGridCycle {m : ℕ} [NeZero m] (hm : 3 ≤ m) (c : Fin m)
    (C : ZMod m→ZMod m) (hc : Function.Bijective C)
    (hCov : baseCycleCover C ⊆ edgeCover {(c.val:ZMod m),1}) : GridCycle 1 m c := by
  classical
  have hEx (i : Fin (1*m)) : ∃ t : Tag 1 m,Sym2.map (colVal m) (edgeRep c t)=
      s(C (finArg m i),C (finArg m i+1)) := (tag_cover c _).mp
        (hCov (mem_image.mpr ⟨finArg m i,mem_univ _,rfl⟩))
  let tags := fun i=>Classical.choose (hEx i)
  have htag (i : Fin (1*m)) : Sym2.map (colVal m) (edgeRep c (tags i))=
      s(C (finArg m i),C (finArg m i+1)) := Classical.choose_spec (hEx i)
  refine ⟨fun i=>vertexOf m (C (finArg m i)),tags,
    (vertexOf_bijective m).comp (hc.comp (finArg_bijective m)),?_,?_⟩
  · intro i j he
    have hh := (htag i).symm.trans ((congrArg (fun x=>Sym2.map (colVal m) (edgeRep c x)) he).trans (htag j))
    exact (finArg_bijective m).injective (base_cycle_edge_inj hm C hc.injective hh)
  · intro i
    apply Sym2.map.injective (colVal_injective m)
    rw [htag,Sym2.map_mk,colVal_vertex,colVal_vertex,finArg_next]

theorem makeGridCycle_tag {m : ℕ} [NeZero m] (hm : 3 ≤ m) (c : Fin m)
    (C : ZMod m→ZMod m) (hc : Function.Bijective C)
    (hCov : baseCycleCover C ⊆ edgeCover {(c.val:ZMod m),1}) (i : Fin (1*m)) :
    Sym2.map (colVal m) (edgeRep c ((makeGridCycle hm c C hc hCov).tags i))=
      s(C (finArg m i),C (finArg m i+1)) := by
  unfold makeGridCycle
  exact Classical.choose_spec ((tag_cover c _).mp (hCov (mem_image.mpr ⟨finArg m i,mem_univ _,rfl⟩)))

noncomputable def colored_one_row {m : ℕ} [NeZero m] (hm : 3 ≤ m) (c : Fin m)
    (hno : NoOpposite ({(c.val:ZMod m),1}:Finset (ZMod m)))
    (hne : (c.val:ZMod m) ≠ 1)
    (C D : ZMod m→ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hdis : Disjoint (baseCycleCover C) (baseCycleCover D))
    (hCov : baseCycleCover C∪baseCycleCover D=edgeCover {(c.val:ZMod m),1}) :
    ColoredPair 1 m c := by
  classical
  let csub : baseCycleCover C ⊆ edgeCover {(c.val:ZMod m),1} := by rw [←hCov]; exact subset_union_left
  let dsub : baseCycleCover D ⊆ edgeCover {(c.val:ZMod m),1} := by rw [←hCov]; exact subset_union_right
  let G := makeGridCycle hm c C hc csub
  let H := makeGridCycle hm c D hd dsub
  refine ⟨G,H,?_,?_⟩
  · intro i j he
    have h1 := makeGridCycle_tag hm c C hc csub i
    have h2 := makeGridCycle_tag hm c D hd dsub j
    have heq := h1.symm.trans ((congrArg (fun x=>Sym2.map (colVal m) (edgeRep c x)) he).trans h2)
    exact disjoint_left.mp hdis
      (mem_image.mpr ⟨finArg m i,mem_univ _,rfl⟩)
      (mem_image.mpr ⟨finArg m j,mem_univ _,heq.symm⟩)
  · intro t
    have ht := (tag_cover c _).mpr ⟨t,rfl⟩
    rw [←hCov] at ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨z,_,hz⟩ := mem_image.mp ht
      obtain ⟨i,rfl⟩ := (finArg_bijective m).surjective z
      exact Or.inl ⟨i,mapped_tag_injective c hno hne ((makeGridCycle_tag hm c C hc csub i).trans hz)⟩
    · obtain ⟨z,_,hz⟩ := mem_image.mp ht
      obtain ⟨i,rfl⟩ := (finArg_bijective m).surjective z
      exact Or.inr ⟨i,mapped_tag_injective c hno hne ((makeGridCycle_tag hm c D hd dsub i).trans hz)⟩

#print axioms colVal_vertex
#print axioms colVal_injective
#print axioms vertexOf_bijective
#print axioms mapped_tag
#print axioms tag_cover
#print axioms mapped_tag_injective
#print axioms finArg_bijective
#print axioms finArg_next
#print axioms base_cycle_edge_inj
#print axioms makeGridCycle
#print axioms makeGridCycle_tag
#print axioms colored_one_row
end CompositeColoredOneRow
