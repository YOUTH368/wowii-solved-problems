/- SPDX-License-Identifier: MIT -/
import CompositeGridSeamInput

namespace CompositeGridLiftTransport
open Finset CompositeColoredGrid CompositeGridSeamInput CompositeGenericSeamSplice
open CompositeCircularSnake CompositeCircularIntervals

def embed {A m : ℕ} (R : ℕ) (v : Vertex A m) : Vertex (A+R) m :=
  (⟨v.1.val,by have := v.1.isLt; omega⟩,v.2)

def insertPoint (A R m : ℕ) (hR : 0 < R) (hm : 0 < m) (r j : ℕ) :
    Vertex (A+R) m :=
  (⟨A+r%R,by have := Nat.mod_lt r hR; omega⟩,⟨j%m,Nat.mod_lt _ hm⟩)

def liftPlace {A m : ℕ} (R : ℕ) (hR : 0 < R) (hm : 0 < m) :
    V (Vertex A m) → Vertex (A+R) m
  | .inl v => embed R v
  | .inr (r,j) => insertPoint A R m hR hm r j

theorem embed_injective {A m : ℕ} (R : ℕ) : Function.Injective (@embed A m R) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg (fun z : Vertex (A+R) m=>z.1.val) h)) (congrArg (fun z : Vertex (A+R) m=>z.2) h)

theorem liftPlace_injOn {A m : ℕ} (R : ℕ) (hR : 0 < R) (hm : 0 < m) :
    Set.InjOn (liftPlace R hR hm : V (Vertex A m)→_) {x|Good m R x} := by
  intro x hx y hy he
  cases x with
  | inl u =>
    cases y with
    | inl v => exact congrArg Sum.inl (embed_injective R he)
    | inr p =>
      rcases p with ⟨r,j⟩
      change r < R ∧ j < m at hy
      have h := congrArg (fun z : Vertex (A+R) m=>z.1.val) he
      change u.1.val=A+r%R at h
      have hu := u.1.isLt
      omega
  | inr p =>
    rcases p with ⟨r,j⟩
    change r < R ∧ j < m at hx
    cases y with
    | inl u =>
      have h := congrArg (fun z : Vertex (A+R) m=>z.1.val) he
      change A+r%R=u.1.val at h
      have hu := u.1.isLt
      omega
    | inr q =>
      rcases q with ⟨s,l⟩
      change s < R ∧ l < m at hy
      have h := congrArg (fun z : Vertex (A+R) m=>z.1.val) he
      have h' := congrArg (fun z : Vertex (A+R) m=>z.2.val) he
      change A+r%R=A+s%R at h
      change j%m=l%m at h'
      rw [Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt hy.1] at h
      rw [Nat.mod_eq_of_lt hx.2,Nat.mod_eq_of_lt hy.2] at h'
      have hr : r=s := by omega
      simp [hr,h']

theorem liftPlace_surjGood {A m : ℕ} (R : ℕ) (hR : 0 < R) (hm : 0 < m) :
    ∀ z : Vertex (A+R) m, ∃ x,Good m R x ∧ liftPlace R hR hm x=z := by
  rintro ⟨r,j⟩
  by_cases hr : r.val < A
  · exact ⟨Sum.inl (⟨r.val,hr⟩,j),trivial,rfl⟩
  · have hr' : r.val-A < R := by have := r.isLt; omega
    refine ⟨Sum.inr (r.val-A,j.val),⟨hr',j.isLt⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · change A+(r.val-A)%R=r.val
      rw [Nat.mod_eq_of_lt hr']; omega
    · exact Nat.mod_eq_of_lt j.isLt

def tagColor {A m : ℕ} {c : Fin m} (C : GridCycle A m c) (R : ℕ)
    (e : Tag (A+R) m) : Prop :=
  if h : e.2.1.val < A then
    ∃ i,C.tags i=(e.1,⟨e.2.1.val,h⟩,e.2.2)
  else if e.1 then
    if e.2.1.val+1=A+R then e.2.2.val∈seamOrigins C
    else if (e.2.1.val-A)%2=0 then (e.2.2.val+1)%m∈seamOrigins C
      else e.2.2.val∈seamOrigins C
  else (e.2.2.val+1)%m∉seamOrigins C

theorem embed_tag_color {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (R : ℕ) (i : Fin (A*m)) :
    tagColor C R ((C.tags i).1,embed R (C.tags i).2) := by
  unfold tagColor
  have he : (embed R (C.tags i).2).1.val < A := (C.tags i).2.1.isLt
  rw [dif_pos he]
  exact ⟨i,rfl⟩

theorem embed_nonseam_incidence {A m : ℕ} {c : Fin m} (R : ℕ) (e : Tag A m)
    (hn : ¬isSeam e) :
    edgeRep c (e.1,embed R e.2)=Sym2.map (embed R) (edgeRep c e) := by
  rcases e with ⟨b,r,j⟩
  unfold edgeRep
  rw [Sym2.map_mk]
  cases b
  · rw [step_column,step_column]
    rfl
  · have hr : r.val+1 < A := by
      have hh : ¬r.val+1=A := fun h=>hn ⟨rfl,h⟩
      have := r.isLt
      omega
    have hr' : (embed R (r,j)).1.val+1 < A+R := by change r.val+1 < A+R; omega
    rw [step_row c (embed R (r,j)) hr',step_row c (r,j) hr]
    rfl

theorem oldEdge_hasTag {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (R : ℕ) (x y : Vertex A m) (h : oldEdge C x y) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=s(embed R x,embed R y) := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨((C.tags i).1,embed R (C.tags i).2),embed_tag_color C R i,?_⟩
  rw [embed_nonseam_incidence R _ hi,he,Sym2.map_mk]

theorem seam_entry_hasTag {A m : ℕ} (hA : 0 < A) {c : Fin m}
    (C : GridCycle A m c) (R : ℕ) (hR : 0 < R) (hm : 0 < m)
    (j : ℕ) (hj : j∈seamOrigins C) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=
      s(embed R (seamStart hA c j),insertPoint A R m hR hm 0 j) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hj
  have hs := (mem_filter.mp hi).2
  have hends := seam_tag_endpoints hA c _ hs
  refine ⟨(true,embed R (seamStart hA c j)),?_,?_⟩
  · rw [←he,←hends.1,←hs.1]
    exact embed_tag_color C R i
  · unfold edgeRep
    have hr : (embed R (seamStart hA c j)).1.val+1 < A+R := by change A-1+1 < A+R; omega
    rw [step_row c _ hr]
    congr 1
    apply Prod.ext <;> apply Fin.ext
    · change A-1+1=A+0%R
      simp only [Nat.zero_mod,add_zero]
      omega
    · rfl

theorem seam_exit_hasTag {A m : ℕ} (hA : 0 < A) {c : Fin m}
    (C : GridCycle A m c) (R : ℕ) (hR : 0 < R) (hm : 0 < m)
    (j : ℕ) (hj : j∈seamOrigins C) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=
      s(insertPoint A R m hR hm (R-1) j,embed R (seamFinish hA c j)) := by
  have hjm := mem_range.mp (seamOrigins_bound C hj)
  let v:=insertPoint A R m hR hm (R-1) j
  have hr : v.1.val+1=A+R := by
    change A+(R-1)%R+1=A+R
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hc : v.2.val=j := Nat.mod_eq_of_lt hjm
  refine ⟨(true,v),?_,?_⟩
  · unfold tagColor
    rw [dif_neg (by change ¬v.1.val < A; omega)]
    simp [hr,hc,hj]
  · unfold edgeRep
    rw [step_wrap c v hr]
    congr 1
    apply Prod.ext
    · rfl
    · exact Fin.ext (by change (v.2.val+c.val)%m=(j+c.val)%m; rw [hc])

theorem inserted_col_hasTag {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (R : ℕ) (hR : 0 < R) (hm : 0 < m) (r j : ℕ) (hr:r < R) (hj:j < m)
    (hF : (j+1)%m∉seamOrigins C) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=
      s(insertPoint A R m hR hm r j,insertPoint A R m hR hm r ((j+1)%m)) := by
  let v:=insertPoint A R m hR hm r j
  have hrv : v.1.val=A+r := by change A+r%R=A+r; rw [Nat.mod_eq_of_lt hr]
  have hjv : v.2.val=j := Nat.mod_eq_of_lt hj
  refine ⟨(false,v),?_,?_⟩
  · unfold tagColor
    rw [dif_neg (by change ¬v.1.val < A; omega)]
    simpa [hjv] using hF
  · unfold edgeRep
    rw [step_column]
    congr 1
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (v.2.val+1)%m=((j+1)%m)%m
      rw [hjv,Nat.mod_mod]

theorem inserted_row_hasTag {A m : ℕ} {c : Fin m} (C : GridCycle A m c)
    (R : ℕ) (hR : 0 < R) (hm : 0 < m) (r j : ℕ) (hr:r+1 < R) (hj:j < m)
    (hF : if r%2=0 then (j+1)%m∈seamOrigins C else j∈seamOrigins C) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=
      s(insertPoint A R m hR hm r j,insertPoint A R m hR hm (r+1) j) := by
  let v:=insertPoint A R m hR hm r j
  have hrv : v.1.val=A+r := by change A+r%R=A+r; rw [Nat.mod_eq_of_lt (by omega)]
  have hjv : v.2.val=j := Nat.mod_eq_of_lt hj
  have hr' : v.1.val+1 < A+R := by omega
  refine ⟨(true,v),?_,?_⟩
  · unfold tagColor
    rw [dif_neg (by change ¬v.1.val < A; omega)]
    simp only [if_true]
    rw [if_neg (by change v.1.val+1 ≠ A+R;omega)]
    rw [hrv,hjv,Nat.add_sub_cancel_left]
    exact hF
  · unfold edgeRep
    rw [step_row c v hr']
    congr 1
    apply Prod.ext
    · apply Fin.ext
      change v.1.val+1=A+(r+1)%R
      rw [hrv,Nat.mod_eq_of_lt hr]
      omega
    · rfl

theorem forward_hasTag {A m : ℕ} (hA : 0 < A) {c : Fin m}
    (C : GridCycle A m c) (R : ℕ) (hR : 0 < R) (hm : 0 < m)
    (x y : V (Vertex A m)) (hx : Good m R x) (hy : Good m R y)
    (he : forward m R (seamOrigins C) (seamStart hA c) (seamFinish hA c) (oldEdge C) x y) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=s(liftPlace R hR hm x,liftPlace R hR hm y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact oldEdge_hasTag C R x y he
    | inr p =>
      rcases p with ⟨r,j⟩
      change r=0 ∧ x=seamStart hA c j ∧ j∈seamOrigins C at he
      obtain ⟨rfl,rfl,hj⟩ := he
      exact seam_entry_hasTag hA C R hR hm j hj
  | inr p =>
    rcases p with ⟨r,j⟩
    change r < R ∧ j < m at hx
    cases y with
    | inl y =>
      change r+1=R ∧ y=seamFinish hA c j ∧ j∈seamOrigins C at he
      obtain ⟨hr,rfl,hj⟩ := he
      have hre : r=R-1 := by omega
      subst r
      exact seam_exit_hasTag hA C R hR hm j hj
    | inr p =>
      rcases p with ⟨s,l⟩
      change s < R ∧ l < m at hy
      change stepClass m (seamOrigins C) (r,j) (s,l) at he
      rcases he with ⟨hr,h|h⟩|⟨hr,hl,hF⟩
      · change r=s at hr
        subst s
        obtain ⟨hEq,hF⟩ := h
        change l=(j+1)%m at hEq
        subst l
        exact inserted_col_hasTag C R hR hm r j hx.1 hx.2 hF
      · change r=s at hr
        subst s
        obtain ⟨hEq,hF⟩ := h
        change j=(l+1)%m at hEq
        subst j
        rw [Sym2.eq_swap]
        exact inserted_col_hasTag C R hR hm r l hy.1 hy.2 hF
      · change r+1=s at hr
        change j=l at hl
        subst s; subst l
        exact inserted_row_hasTag C R hR hm r j hy.1 hx.2 hF

theorem liftClass_hasTag {A m : ℕ} (hA : 0 < A) {c : Fin m}
    (C : GridCycle A m c) (R : ℕ) (hR : 0 < R) (hm : 0 < m)
    (x y : V (Vertex A m)) (hx : Good m R x) (hy : Good m R y)
    (he : LiftClass m R (seamOrigins C) (seamStart hA c) (seamFinish hA c) (oldEdge C) x y) :
    ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=s(liftPlace R hR hm x,liftPlace R hR hm y) := by
  rcases he with h|h
  · exact forward_hasTag hA C R hR hm x y hx hy h
  · rw [Sym2.eq_swap]
    exact forward_hasTag hA C R hR hm y x hy hx h

#print axioms embed_injective
#print axioms liftPlace_injOn
#print axioms liftPlace_surjGood
#print axioms embed_tag_color
#print axioms embed_nonseam_incidence
#print axioms oldEdge_hasTag
#print axioms seam_entry_hasTag
#print axioms seam_exit_hasTag
#print axioms inserted_col_hasTag
#print axioms inserted_row_hasTag
#print axioms forward_hasTag
#print axioms liftClass_hasTag
end CompositeGridLiftTransport
