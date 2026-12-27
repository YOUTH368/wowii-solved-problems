/- SPDX-License-Identifier: MIT -/
import CompositeParallelBase

namespace CompositeCartesianTranspose
open CompositeColoredGrid CompositeParallelBase

def trVert {A m : ℕ} (v : Vertex A m) : Vertex m A := (v.2,v.1)
def trTag {A m : ℕ} (e : Tag A m) : Tag m A := (!e.1,trVert e.2)

theorem trVert_bijective (A m : ℕ) : Function.Bijective (@trVert A m) := by
  constructor
  · rintro ⟨r,j⟩ ⟨s,l⟩ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨j,r⟩; exact ⟨(r,j),rfl⟩

theorem trTag_bijective (A m : ℕ) : Function.Bijective (@trTag A m) := by
  constructor
  · rintro ⟨b,v⟩ ⟨d,w⟩ h
    apply Prod.ext
    · have he := congrArg Prod.fst h
      cases b <;> cases d <;> simp [trTag] at he ⊢
    · exact (trVert_bijective A m).injective (congrArg Prod.snd h)
  · rintro ⟨b,j,r⟩
    exact ⟨(!b,r,j),by simp [trTag,trVert]⟩

theorem trStep {A m : ℕ} (hA : 0 < A) (c : Fin m) (hc : c.val=0) (e : Tag A m) :
    trVert (step c e)=step (⟨0,hA⟩:Fin A) (trTag e) := by
  rcases e with ⟨b,r,j⟩
  cases b
  · change trVert (step c (false,(r,j)))=step (⟨0,hA⟩:Fin A) (true,(j,r))
    rw [step_column]
    by_cases hj : j.val+1 < m
    · rw [step_row _ _ hj]
      apply Prod.ext
      · apply Fin.ext
        change (nextIndex j).val=j.val+1
        rw [nextIndex_val,if_neg (by omega)]
      · rfl
    · have he : j.val+1=m := by have := j.isLt;omega
      rw [step_wrap _ _ he]
      apply Prod.ext
      · apply Fin.ext
        change (nextIndex j).val=0
        rw [nextIndex_val,if_pos he]
      · apply Fin.ext
        change r.val=(r.val+0)%A
        simp [Nat.mod_eq_of_lt r.isLt]
  · change trVert (step c (true,(r,j)))=step (⟨0,hA⟩:Fin A) (false,(j,r))
    rw [step_column]
    by_cases hr : r.val+1 < A
    · rw [step_row _ _ hr]
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change r.val+1=(nextIndex r).val
        rw [nextIndex_val,if_neg (by omega)]
    · have he : r.val+1=A := by have := r.isLt;omega
      rw [step_wrap _ _ he]
      apply Prod.ext
      · apply Fin.ext
        change (j.val+c.val)%m=j.val
        rw [hc]
        simp [Nat.mod_eq_of_lt j.isLt]
      · apply Fin.ext
        change 0=(nextIndex r).val
        rw [nextIndex_val,if_pos he]

theorem trRep {A m : ℕ} (hA : 0 < A) (c : Fin m) (hc : c.val=0) (e : Tag A m) :
    Sym2.map trVert (edgeRep c e)=edgeRep (⟨0,hA⟩:Fin A) (trTag e) := by
  unfold edgeRep
  rw [Sym2.map_mk,trStep hA c hc]
  rfl

def trPos {A m : ℕ} (i : Fin (m*A)) : Fin (A*m) := ⟨i.val,Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m A)⟩

theorem trPos_bijective (A m : ℕ) : Function.Bijective (@trPos A m) := by
  constructor
  · intro x y he
    exact Fin.ext (congrArg (fun z : Fin (A*m)=>z.val) he)
  · intro x
    exact ⟨⟨x.val,Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm A m)⟩,Fin.ext rfl⟩

theorem trPos_next {A m : ℕ} (i : Fin (m*A)) : trPos (nextIndex i)=nextIndex (trPos i) := by
  apply Fin.ext
  change (i.val+1)%(m*A)=(i.val+1)%(A*m)
  exact congrArg (fun z : ℕ => (i.val+1)%z) (Nat.mul_comm m A)

def trCycle {A m : ℕ} (hA : 0 < A) {c : Fin m} (hc : c.val=0) (C : GridCycle A m c) :
    GridCycle m A (⟨0,hA⟩:Fin A) where
  vertices := trVert ∘ C.vertices ∘ trPos
  tags := trTag ∘ C.tags ∘ trPos
  vertices_bijective := (trVert_bijective A m).comp (C.vertices_bijective.comp (trPos_bijective A m))
  tags_injective := (trTag_bijective A m).injective.comp (C.tags_injective.comp (trPos_bijective A m).injective)
  incidence := by
    intro i
    change edgeRep _ (trTag (C.tags (trPos i)))=s(trVert (C.vertices (trPos i)),trVert (C.vertices (trPos (nextIndex i))))
    rw [←trRep hA c hc,C.incidence,Sym2.map_mk,trPos_next]

def transposePair {A m : ℕ} (hA : 0 < A) {c : Fin m} (hc : c.val=0) (P : ColoredPair A m c) :
    ColoredPair m A (⟨0,hA⟩:Fin A) where
  first := trCycle hA hc P.first
  second := trCycle hA hc P.second
  disjoint := by
    intro i j h
    exact P.disjoint (trPos i) (trPos j) ((trTag_bijective A m).injective h)
  cover := by
    intro e
    obtain ⟨t,rfl⟩ := (trTag_bijective A m).surjective e
    rcases P.cover t with ⟨i,hi⟩|⟨i,hi⟩
    · obtain ⟨z,rfl⟩ := (trPos_bijective A m).surjective i
      exact Or.inl ⟨z,congrArg trTag hi⟩
    · obtain ⟨z,rfl⟩ := (trPos_bijective A m).surjective i
      exact Or.inr ⟨z,congrArg trTag hi⟩

theorem trCycle_H_of_V {A m : ℕ} (hA : 0 < A) {c : Fin m} (hc : c.val=0) (C : GridCycle A m c)
    (h : HasVSeam C) : HasHSeam (trCycle hA hc C) := by
  obtain ⟨i,hi,hj⟩ := h
  obtain ⟨z,rfl⟩ := (trPos_bijective A m).surjective i
  exact ⟨z,by simp [trCycle,trTag,trVert,hi],hj⟩

theorem trCycle_V_of_H {A m : ℕ} (hA : 0 < A) {c : Fin m} (hc : c.val=0) (C : GridCycle A m c)
    (h : HasHSeam C) : HasVSeam (trCycle hA hc C) := by
  obtain ⟨i,hi,hj⟩ := h
  obtain ⟨z,rfl⟩ := (trPos_bijective A m).surjective i
  exact ⟨z,by simp [trCycle,trTag,trVert,hi],hj⟩

#print axioms trVert_bijective
#print axioms trTag_bijective
#print axioms trStep
#print axioms trRep
#print axioms trPos_bijective
#print axioms trPos_next
#print axioms trCycle_H_of_V
#print axioms trCycle_V_of_H
end CompositeCartesianTranspose
