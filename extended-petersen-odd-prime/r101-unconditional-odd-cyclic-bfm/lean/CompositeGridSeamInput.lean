/- SPDX-License-Identifier: MIT -/
import CompositeColoredGrid
import CompositeGenericSeamSplice
import CompositeCyclicList

namespace CompositeGridSeamInput
open Finset CompositeColoredGrid CompositeGenericSeamSplice CompositeCyclicList

def zindex (N : ℕ) [NeZero N] (z : ZMod N) : Fin N := ⟨z.val,z.val_lt⟩

theorem zindex_bijective (N : ℕ) [NeZero N] : Function.Bijective (zindex N) := by
  constructor
  · intro x y h
    apply ZMod.val_injective
    exact congrArg Fin.val h
  · intro i
    refine ⟨(i.val:ZMod N),Fin.ext ?_⟩
    exact ZMod.val_natCast_of_lt i.isLt

theorem zindex_next (N : ℕ) [NeZero N] (z : ZMod N) :
    zindex N (z+1)=nextIndex (zindex N z) := by
  apply Fin.ext
  change (z+1).val=(z.val+1)%N
  have he : z+1=((z.val+1:ℕ):ZMod N) := by simp
  rw [he,ZMod.val_natCast]

noncomputable def inputIndex {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) : Fin (A*m) :=
  (Equiv.ofBijective C.vertices C.vertices_bijective).symm x

theorem inputIndex_vertex {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (i : Fin (A*m)) : inputIndex C (C.vertices i)=i := by simp [inputIndex]

theorem vertex_inputIndex {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) : C.vertices (inputIndex C x)=x := by
  exact (Equiv.ofBijective C.vertices C.vertices_bijective).apply_symm_apply x

def isSeam {A m : ℕ} (e : Tag A m) : Prop := e.1=true ∧ e.2.1.val+1=A
instance {A m : ℕ} (e : Tag A m) : Decidable (isSeam e) := by unfold isSeam; infer_instance

noncomputable def seamOrigins {A m : ℕ} {c : Fin m} (C : GridCycle A m c) : Finset ℕ :=
  ((univ : Finset (Fin (A*m))).filter (fun i=>isSeam (C.tags i))).image fun i=>(C.tags i).2.2.val

theorem seamOrigins_bound {A m : ℕ} {c : Fin m} (C : GridCycle A m c) :
    seamOrigins C⊆range m := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (C.tags i).2.2.isLt

theorem seamOrigins_nonempty {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (hC : HasHSeam C) : (seamOrigins C).Nonempty := by
  obtain ⟨i,hi⟩ := hC
  exact ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩

def seamStart {A m : ℕ} (hA:0 < A) (c : Fin m) (j : ℕ) : Vertex A m :=
    (⟨A-1,by omega⟩,⟨j%m,Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩)

def seamFinish {A m : ℕ} (hA:0 < A) (c : Fin m) (j : ℕ) : Vertex A m :=
    (⟨0,hA⟩,⟨(j+c.val)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩)

theorem seam_tag_endpoints {A m : ℕ} (hA:0 < A) (c : Fin m) (e : Tag A m)
    (he : isSeam e) :
    e.2=seamStart hA c e.2.2.val ∧ step c e=seamFinish hA c e.2.2.val := by
  rcases e with ⟨b,r,j⟩
  obtain ⟨rfl,hr⟩ := he
  change r.val+1=A at hr
  constructor
  · apply Prod.ext
    · apply Fin.ext
      change r.val=A-1
      omega
    · exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
  · rw [step_wrap c _ hr]
    rfl

noncomputable def seamInput {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) : Option (ℕ×Bool) :=
  let e:=C.tags (inputIndex C x)
  if isSeam e then some (e.2.2.val,decide (x ≠ seamStart hA c e.2.2.val)) else none

def oldEdge {A m : ℕ} {c : Fin m} (C : GridCycle A m c) (x y : Vertex A m) : Prop :=
  ∃ i, ¬isSeam (C.tags i) ∧ edgeRep c (C.tags i)=s(x,y)

theorem seamInput_some {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) (j : ℕ) (b : Bool) (he : seamInput hA C x=some (j,b)) :
    isSeam (C.tags (inputIndex C x)) ∧
    (C.tags (inputIndex C x)).2.2.val=j ∧
    b=decide (x ≠ seamStart hA c j) := by
  unfold seamInput at he
  dsimp only at he
  split at he
  · rename_i hs
    simp only [Option.some.injEq,Prod.mk.injEq] at he
    exact ⟨hs,he.1,by rw [←he.1]; exact he.2.symm⟩
  · contradiction

theorem seamInput_cover {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (j : ℕ) (hj : j∈seamOrigins C) : ∃ x b,seamInput hA C x=some (j,b) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hs := (mem_filter.mp hi).2
  refine ⟨C.vertices i,decide (C.vertices i ≠ seamStart hA c (C.tags i).2.2.val),?_⟩
  simp [seamInput,inputIndex_vertex,hs]

theorem seamInput_unique {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (x y : Vertex A m) (j : ℕ) (b d : Bool)
    (hx : seamInput hA C x=some (j,b)) (hy : seamInput hA C y=some (j,d)) : x=y := by
  obtain ⟨hsx,hjx,_⟩ := seamInput_some hA C x j b hx
  obtain ⟨hsy,hjy,_⟩ := seamInput_some hA C y j d hy
  have he : C.tags (inputIndex C x)=C.tags (inputIndex C y) := by
    apply Prod.ext
    · exact hsx.1.trans hsy.1.symm
    · apply Prod.ext
      · apply Fin.ext
        have h1 := hsx.2
        have h2 := hsy.2
        omega
      · exact Fin.ext (hjx.trans hjy.symm)
  have hi := C.tags_injective he
  rw [←vertex_inputIndex C x,←vertex_inputIndex C y,hi]

theorem oldInput_seamEnds {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) (j : ℕ) (b : Bool) (he : seamInput hA C x=some (j,b)) :
    j∈seamOrigins C ∧ (if b then
      x=seamFinish hA c j ∧ C.vertices (nextIndex (inputIndex C x))=seamStart hA c j
      else x=seamStart hA c j ∧ C.vertices (nextIndex (inputIndex C x))=seamFinish hA c j) := by
  obtain ⟨hs,hj,hb⟩ := seamInput_some hA C x j b he
  refine ⟨mem_image.mpr ⟨inputIndex C x,mem_filter.mpr ⟨mem_univ _,hs⟩,hj⟩,?_⟩
  have hends := seam_tag_endpoints hA c _ hs
  have h := C.incidence (inputIndex C x)
  unfold edgeRep at h
  rw [hends.1,hends.2,hj,vertex_inputIndex] at h
  rw [Sym2.eq_iff] at h
  cases b
  · have hx : x=seamStart hA c j := by simpa using hb.symm
    simp only [Bool.false_eq_true,if_false]
    rcases h with h|h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact ⟨hx,h.1.symm.trans (hx.symm.trans h.2.symm)⟩
  · have hx : x ≠ seamStart hA c j := by simpa using hb.symm
    simp only [if_true]
    rcases h with h|h
    · exact False.elim (hx h.1.symm)
    · exact ⟨h.2.symm,h.1.symm⟩

theorem oldInput_none {A m : ℕ} (hA:0 < A) {c : Fin m} (C : GridCycle A m c)
    (x : Vertex A m) (he : seamInput hA C x=none) :
    oldEdge C x (C.vertices (nextIndex (inputIndex C x))) := by
  have hs : ¬isSeam (C.tags (inputIndex C x)) := by
    intro h
    simp [seamInput,h] at he
  refine ⟨inputIndex C x,hs,?_⟩
  have hh := C.incidence (inputIndex C x)
  rw [vertex_inputIndex C x] at hh
  exact hh

/-- Input from a genuinely tagged finite cyclic enumeration. The old
seam labels are used explicitly, including the case of parallel copies. -/
theorem colored_cycle_spliced {A m : ℕ} (hA : 0 < A) {c : Fin m} (C : GridCycle A m c)
    (hN : 3 ≤ A*m) (hC : HasHSeam C) (R : ℕ) (hR : R%2=0) (hR0 : 0 < R) :
    ∃ W : List (V (Vertex A m)), ∃ a : V (Vertex A m),
      W.Nodup ∧ (∀ x,x∈W ↔ Good m R x) ∧ W.head?=some a ∧
      (W++[a]).IsChain (LiftClass m R (seamOrigins C) (seamStart hA c) (seamFinish hA c) (oldEdge C)) := by
  have : NeZero (A*m) := ⟨by omega⟩
  let F := fun z : ZMod (A*m)=>C.vertices (zindex (A*m) z)
  have hf : Function.Bijective F := C.vertices_bijective.comp (zindex_bijective _)
  obtain ⟨L,σ,a,hN',hS,hH,hchain,_,hσ,_⟩ :=
    enumeration_to_list (A*m) hN F hf (fun _ _=>True) (fun _=>trivial)
  have hσ' (x : Vertex A m) : σ x=C.vertices (nextIndex (inputIndex C x)) := by
    obtain ⟨z,rfl⟩ := hf.surjective x
    rw [hσ]
    change C.vertices (zindex (A*m) (z+1))=C.vertices (nextIndex (inputIndex C (C.vertices (zindex (A*m) z))))
    rw [inputIndex_vertex,zindex_next]
  obtain ⟨W,hW,hGood,hHead,hChain⟩ := splice_cycle m R (seamOrigins C)
    (seamOrigins_bound C) (seamOrigins_nonempty C hC) (Nat.zero_lt_of_lt c.isLt) hR hR0
    (seamStart hA c) (seamFinish hA c) (oldEdge C) σ (seamInput hA C)
    (fun x j b he=>by rw [hσ']; exact oldInput_seamEnds hA C x j b he)
    (fun x he=>Or.inl (by rw [hσ']; exact oldInput_none hA C x he))
    (seamInput_unique hA C) (seamInput_cover hA C) L a hN' hS hH hchain
  exact ⟨W,Sum.inl a,hW,hGood,hHead,hChain⟩

#print axioms zindex_bijective
#print axioms zindex_next
#print axioms inputIndex_vertex
#print axioms vertex_inputIndex
#print axioms seamOrigins_bound
#print axioms seamOrigins_nonempty
#print axioms seam_tag_endpoints
#print axioms seamInput_some
#print axioms seamInput_cover
#print axioms seamInput_unique
#print axioms oldInput_seamEnds
#print axioms oldInput_none
#print axioms colored_cycle_spliced
end CompositeGridSeamInput
