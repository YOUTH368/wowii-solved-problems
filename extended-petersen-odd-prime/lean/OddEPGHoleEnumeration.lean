/- SPDX-License-Identifier: MIT -/
import OddEPGHoleNear
set_option warningAsError true
namespace OddEPG
open Set EPGHole

def supportAt {V : Type*} {k : ℕ} (f : Fin (2*k) → V) (q : Fin (2*k)) :
    { v // v∈range f } :=
  ⟨f q,⟨q,rfl⟩⟩

theorem supportAt_bijective {V : Type*} {k : ℕ} (f : Fin (2*k) → V)
    (hf : Function.Injective f) : Function.Bijective (supportAt f) := by
  constructor
  · intro q q' h
    exact hf (congrArg Subtype.val h)
  · rintro ⟨v,hv⟩
    obtain ⟨q,hq⟩ := hv
    exact ⟨q,Subtype.ext hq⟩

noncomputable def supportEquiv {V : Type*} {k : ℕ} (f : Fin (2*k) → V)
    (hf : Function.Injective f) : Fin (2*k) ≃ { v // v∈range f } :=
  Equiv.ofBijective (supportAt f) (supportAt_bijective f hf)

noncomputable def sidePosEquiv (k : ℕ) (b : Bool) : Fin k × Bool ≃ Fin (2*k) :=
  Equiv.ofBijective (sidePos b) ⟨sidePos_injective b,sidePos_surjective b⟩

section Prime
variable (k : ℕ) [Fact (4*k+1).Prime]

/-- This list enumerates near-perfect matchings by the same support labels in
both layers. -/
noncomputable def supportNearList (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    List (List (Edge (ZMod (4*k+1)))) :=
  List.ofFn (fun q => nearAtHole k order sw f hf b (supportAt f q))

/-- The support-index enumeration is a permutation of any enumeration of all
prime-cycle slot/endpoint pairs. -/
theorem support_near_perm_slots (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (e : Fin (2*k) ≃ Fin k × Bool) :
    (supportNearList k order sw f hf b).Perm
      (List.ofFn (fun q => nearAtSlot k order sw f b (e q))) := by
  let σ : Equiv.Perm (Fin (2*k)) :=
    (e.trans (holeEquiv k order sw f hf b)).trans (supportEquiv f hf).symm
  let fn := fun q : Fin (2*k) => nearAtHole k order sw f hf b (supportAt f q)
  have hperm := (σ.ofFn_comp_perm fn).symm
  have heq : fn ∘ σ = fun q => nearAtSlot k order sw f b (e q) := by
    funext q
    unfold fn σ
    simp only [Function.comp_apply]
    change nearAtHole k order sw f hf b
      ((supportEquiv f hf) ((supportEquiv f hf).symm ((holeEquiv k order sw f hf b) (e q)))) = _
    rw [Equiv.apply_symm_apply]
    simp only [nearAtHole,Equiv.symm_apply_apply]
  rw [heq] at hperm
  exact hperm

omit [Fact (4*k+1).Prime] in
/-- An enumeration of index/endpoint pairs is permutation equivalent to
the slot order false, true used by the prime path decomposition. -/
theorem slot_pair_enum_perm (e : Fin (2*k) ≃ Fin k × Bool) :
    (List.ofFn e).Perm ((List.finRange k) ×ˢ [false,true]) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr e.injective)
    ((List.nodup_finRange k).product (by simp))).mpr
  rintro ⟨i,b⟩
  rw [List.mem_ofFn,List.mem_product]
  constructor
  · intro _
    exact ⟨by simp,by cases b <;> simp⟩
  · intro _
    exact e.surjective (i,b)

/-- Actual support-indexed near edge aggregate can be regrouped into both
near pieces of each canonically selected prime cycle. -/
theorem support_near_flatten_perm (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    (supportNearList k order sw f hf b).flatten.Perm
      ((List.finRange k).flatMap (fun i =>
        nearAtSlot k order sw f b (i,false) ++ nearAtSlot k order sw f b (i,true))) := by
  let e := (sidePosEquiv k false).symm
  have h₁ := support_near_perm_slots k order sw f hf b e
  have h₂ := (slot_pair_enum_perm k e).map (nearAtSlot k order sw f b)
  have he : List.map (nearAtSlot k order sw f b) (List.ofFn e) =
      List.ofFn (fun q => nearAtSlot k order sw f b (e q)) := by
    rw [List.map_ofFn]
    rfl
  rw [he] at h₂
  have h₃ := (h₁.trans h₂).flatten
  apply h₃.trans
  have heq : ((List.finRange k ×ˢ [false,true]).map (nearAtSlot k order sw f b)).flatten =
      (List.finRange k).flatMap (fun i =>
        nearAtSlot k order sw f b (i,false) ++ nearAtSlot k order sw f b (i,true)) := by
    change ((List.finRange k).flatMap (fun i => [(i,false),(i,true)])).flatMap _ = _
    rw [List.flatMap_assoc]
    congr 1
    funext i
    simp
  rw [heq]

end Prime

variable (k : ℕ)

/-- Common support enumerated once, as physical vertex labels, with no duplicates. -/
def supportVertices {V : Type*} {l : ℕ} (f : Fin (2*l) → V) : List V := List.ofFn f

theorem supportVertices_count {V : Type*} [DecidableEq V] {l : ℕ}
    (f : Fin (2*l) → V) (hf : Function.Injective f) (v : V) :
    (supportVertices f).count v = if v∈range f then 1 else 0 := by
  classical
  have hn : (supportVertices f).Nodup := List.nodup_ofFn.mpr hf
  rw [hn.count]
  congr 1
  exact propext List.mem_ofFn

def allVertices (k : ℕ) : List (ZMod (4*k+1)) :=
  List.ofFn (fun i : Fin (4*k+1) => (i.val : ZMod (4*k+1)))

theorem allVertices_nodup : (allVertices k).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  apply Fin.ext
  have he' := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at he'

theorem allVertices_mem (v : ZMod (4*k+1)) : v∈allVertices k :=
  List.mem_ofFn.mpr ⟨⟨v.val,v.val_lt⟩,ZMod.natCast_zmod_val v⟩

theorem allVertices_count (v : ZMod (4*k+1)) :
    (allVertices k).count v=1 := by
  rw [(allVertices_nodup k).count,if_pos (allVertices_mem k v)]

noncomputable def outsideVertices (f : Fin (2*k) → ZMod (4*k+1)) : List (ZMod (4*k+1)) := by
  classical
  exact (allVertices k).filter (fun v => decide (v∉range f))

theorem outsideVertices_count (f : Fin (2*k) → ZMod (4*k+1)) (v : ZMod (4*k+1)) :
    (outsideVertices k f).count v = if v∈range f then 0 else 1 := by
  classical
  have hn : (outsideVertices k f).Nodup := (allVertices_nodup k).filter _
  rw [hn.count]
  have hm : v∈outsideVertices k f ↔ v∉range f := by
    unfold outsideVertices
    simp only [List.mem_filter,decide_eq_true_eq,allVertices_mem,true_and]
  by_cases h : v∈range f
  · rw [if_pos h,if_neg (fun hv => (hm.mp hv) h)]
  · rw [if_neg h,if_pos (hm.mpr h)]

theorem support_outside_perm (f : Fin (2*k) → ZMod (4*k+1))
    (hf : Function.Injective f) :
    (outsideVertices k f ++ supportVertices f).Perm (allVertices k) := by
  classical
  apply List.perm_iff_count.mpr
  intro v
  rw [List.count_append,outsideVertices_count,supportVertices_count f hf,allVertices_count]
  split <;> simp_all

#print axioms supportAt_bijective
#print axioms support_near_perm_slots
#print axioms support_near_flatten_perm
#print axioms supportVertices_count
#print axioms outsideVertices_count
#print axioms support_outside_perm
end OddEPG
