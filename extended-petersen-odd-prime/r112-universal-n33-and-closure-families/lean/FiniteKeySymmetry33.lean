/- SPDX-License-Identifier: MIT -/
import FiniteKeyBase33
import Mathlib.Data.Nat.GCD.Basic

namespace FiniteKeySymmetry33
open Finset FiniteKeyBase33
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Complete small modular arithmetic, independent of any certificate table.
The ten folded unit representatives lie in [0,16]. -/
theorem folded_scaled_fin : ∀ (u : Fin 17) (a b : Fin 33),
    folded ((u.val*a.val)%33) ((u.val*b.val)%33)=foldMul u.val (folded a.val b.val) := by decide

theorem scaled_inj_fin : ∀ (u : Fin 17), u.val.Coprime 33 →
    ∀ a b : Fin 33, (u.val*a.val)%33=(u.val*b.val)%33 → a=b := by decide

theorem folded_inj_fin : ∀ (u : Fin 17), u.val.Coprime 33 →
    ∀ a b : Fin 17, foldMul u.val a.val=foldMul u.val b.val → a=b := by decide

theorem foldMul_bounds_fin : ∀ (u : Fin 17), u.val.Coprime 33 →
    ∀ a : Fin 17, 0<a.val → 0<foldMul u.val a.val ∧ foldMul u.val a.val≤16 := by decide

theorem scaled_inj (u a b : ℕ) (hu : u<17) (hc : u.Coprime 33) (ha : a<33) (hb : b<33)
    (he : (u*a)%33=(u*b)%33) : a=b :=
  congrArg Fin.val (scaled_inj_fin ⟨u,hu⟩ hc ⟨a,ha⟩ ⟨b,hb⟩ he)

theorem folded_inj (u a b : ℕ) (hu : u<17) (hc : u.Coprime 33) (ha : a≤16) (hb : b≤16)
    (he : foldMul u a=foldMul u b) : a=b :=
  congrArg Fin.val (folded_inj_fin ⟨u,hu⟩ hc ⟨a,by omega⟩ ⟨b,by omega⟩ he)

theorem foldMul_bounds (u a : ℕ) (hu : u<17) (hc : u.Coprime 33) (ha : 0<a)
    (hb : a≤16) : 0<foldMul u a ∧ foldMul u a≤16 :=
  foldMul_bounds_fin ⟨u,hu⟩ hc ⟨a,by omega⟩ ha

theorem fN_bound (P : List ℕ) (h : GoodIndexed P) (i : Fin 16) : fN P i<33 := by
  exact of_decide_eq_true (List.all_eq_true.mp h.2.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem dN_bounds (P : List ℕ) (h : GoodIndexed P) (b : Bool) (i : Fin 8) :
    0<dN P b i ∧ dN P b i≤16 := by
  have hm : dN P b i∈allD P := by
    cases b
    · exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hh := List.all_eq_true.mp h.2.2.2 _ hm
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2⟩

theorem dN_injective (P : List ℕ) (h : GoodIndexed P) :
    Function.Injective (fun p : Bool×Fin 8=>dN P p.1 p.2) := by
  obtain ⟨hL,hR,hD⟩:=List.nodup_append'.mp h.2.2.1
  intro ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c
  · exact Prod.ext rfl (List.nodup_ofFn.mp hL he)
  · exact False.elim (List.disjoint_left.mp hD (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,he.symm⟩))
  · exact False.elim (List.disjoint_left.mp hD (List.mem_ofFn.mpr ⟨j,rfl⟩) (List.mem_ofFn.mpr ⟨i,he⟩))
  · exact Prod.ext rfl (List.nodup_ofFn.mp hR he)

def shiftSlot (sw : Bool) (p : Bool×Fin 8) : Bool×Fin 8 :=
  if sw then if p.1 then (false,p.2+1) else (true,p.2) else p

theorem shiftSlot_inj : ∀ sw, Function.Injective (shiftSlot sw) := by
  have h : ∀ (sw b c : Bool) (i j : Fin 8), shiftSlot sw (b,i)=shiftSlot sw (c,j) → (b,i)=(c,j) := by decide
  intro sw a b he
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  exact h sw x y i j he

theorem position_shift_inj : ∀ (sw : Bool) (i j : Fin 16),
    i+(if sw then 1 else 0)=j+(if sw then 1 else 0) → i=j := by decide

theorem epos_shift : ∀ (sw b : Bool) (i : Fin 8),
    epos b i+(if sw then 1 else 0) = epos (shiftSlot sw (b,i)).1 (shiftSlot sw (b,i)).2 := by decide

theorem epos_shift_succ : ∀ (sw b : Bool) (i : Fin 8),
    (epos b i+1)+(if sw then 1 else 0) =
      epos (shiftSlot sw (b,i)).1 (shiftSlot sw (b,i)).2+1 := by decide

theorem transform_fN (P : List ℕ) (u : ℕ) (sw : Bool) (i : Fin 16) :
    fN (rotatedScaled P u sw) i=(u*fN P (i+(if sw then 1 else 0)))%33 := by
  unfold fN rotatedScaled
  rw [getElem!_pos _ _ (by simp)]
  simp only [List.getElem_ofFn]
  rfl

theorem transform_dN (P : List ℕ) (h : GoodIndexed P) (u : ℕ) (hu : u<17)
    (sw b : Bool) (i : Fin 8) :
    dN (rotatedScaled P u sw) b i =
      foldMul u (dN P (shiftSlot sw (b,i)).1 (shiftSlot sw (b,i)).2) := by
  simp only [dN]
  rw [transform_fN,transform_fN,epos_shift,epos_shift_succ]
  exact folded_scaled_fin ⟨u,hu⟩ ⟨_,fN_bound P h _⟩ ⟨_,fN_bound P h _⟩

theorem transform_dN_bounds (P : List ℕ) (h : GoodIndexed P) (u : ℕ) (hu : u<17)
    (hc : u.Coprime 33) (sw b : Bool) (i : Fin 8) :
    0<dN (rotatedScaled P u sw) b i ∧ dN (rotatedScaled P u sw) b i≤16 := by
  rw [transform_dN P h u hu sw b i]
  exact foldMul_bounds u _ hu hc (dN_bounds P h _ _).1 (dN_bounds P h _ _).2

theorem transform_dN_injective (P : List ℕ) (h : GoodIndexed P) (u : ℕ) (hu : u<17)
    (hc : u.Coprime 33) (sw : Bool) :
    Function.Injective (fun p : Bool×Fin 8=>dN (rotatedScaled P u sw) p.1 p.2) := by
  intro p q he
  change dN (rotatedScaled P u sw) p.1 p.2=dN (rotatedScaled P u sw) q.1 q.2 at he
  rw [transform_dN P h u hu,transform_dN P h u hu] at he
  apply shiftSlot_inj sw
  apply dN_injective P h
  exact folded_inj u _ _ hu hc (dN_bounds P h _ _).2 (dN_bounds P h _ _).2 he

theorem transform_good (P : List ℕ) (h : GoodIndexed P) (u : ℕ) (hu : u<17)
    (hc : u.Coprime 33) (sw : Bool) : GoodIndexed (rotatedScaled P u sw) := by
  let Q := rotatedScaled P u sw
  have hf : Function.Injective (fN Q) := by
    intro i j he
    change fN (rotatedScaled P u sw) i=fN (rotatedScaled P u sw) j at he
    rw [transform_fN,transform_fN] at he
    have he' := scaled_inj u _ _ hu hc (fN_bound P h _) (fN_bound P h _) he
    have he'' := List.nodup_ofFn.mp h.1 he'
    exact position_shift_inj sw i j he''
  have hd := transform_dN_injective P h u hu hc sw
  refine ⟨List.nodup_ofFn.mpr hf,?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [transform_fN]
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  · unfold allD
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_ofFn.mpr (fun i j he=>congrArg Prod.snd (hd (a₁:=(false,i)) (a₂:=(false,j)) he)),
      List.nodup_ofFn.mpr (fun i j he=>congrArg Prod.snd (hd (a₁:=(true,i)) (a₂:=(true,j)) he)),?_⟩
    apply List.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp ha
    obtain ⟨j,hj⟩:=List.mem_ofFn.mp hb
    exact Bool.false_ne_true (congrArg Prod.fst (hd (a₁:=(false,i)) (a₂:=(true,j)) (hi.trans hj.symm)))
  · apply List.all_eq_true.mpr
    intro a ha
    rcases List.mem_append.mp ha with hl|hr
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (transform_dN_bounds P h u hu hc sw false i).1,
        decide_eq_true (transform_dN_bounds P h u hu hc sw false i).2⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (transform_dN_bounds P h u hu hc sw true i).1,
        decide_eq_true (transform_dN_bounds P h u hu hc sw true i).2⟩

theorem transform_side (P : List ℕ) (h : GoodIndexed P) (u : ℕ) (hu : u<17)
    (sw : Bool) : sideN (rotatedScaled P u sw) =
      (if sw then rightN P else sideN P).image (foldMul u) := by
  ext x
  simp only [sideN,rightN,mem_image,mem_univ,true_and]
  cases sw
  · simp only [Bool.false_eq_true,if_false,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨dN P false i,⟨i,rfl⟩,(transform_dN P h u hu false false i).symm⟩
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,transform_dN P h u hu false false i⟩
  · simp only [if_true,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨dN P true i,⟨i,rfl⟩,(transform_dN P h u hu true false i).symm⟩
    · rintro ⟨a,⟨i,rfl⟩,rfl⟩
      exact ⟨i,transform_dN P h u hu true false i⟩

#print axioms folded_scaled_fin
#print axioms scaled_inj_fin
#print axioms folded_inj_fin
#print axioms foldMul_bounds_fin
#print axioms transform_good
#print axioms transform_side
end FiniteKeySymmetry33
