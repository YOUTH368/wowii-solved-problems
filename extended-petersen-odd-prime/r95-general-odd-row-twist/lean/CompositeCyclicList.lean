/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowFirst

namespace CompositeCyclicList
open CompositeSnakeCover
variable {X : Type*}

/-- A spanning duplicate-free list is a cyclic enumeration, with
positions interpreted modulo its (nonzero) length. -/
def listCycle (n : ℕ) [NeZero n] (L : List X) (hL : L.length=n) (z : ZMod n) : X :=
  L[z.val]'(by rw [hL]; exact z.val_lt)

theorem listCycle_bijective (n : ℕ) [NeZero n] (L : List X) (hL : L.length=n)
    (hN : L.Nodup) (hS : ∀ x, x∈L) : Function.Bijective (listCycle n L hL) := by
  constructor
  · intro x y he
    apply ZMod.val_injective
    exact hN.getElem_inj_iff.mp he
  · intro x
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hS x)
    refine ⟨(i:ZMod n),?_⟩
    unfold listCycle
    have hv : (i:ZMod n).val=i := ZMod.val_natCast_of_lt (by omega)
    simpa only [hv] using he

theorem listCycle_next (n : ℕ) [NeZero n] (L : List X) (hL : L.length=n)
    (hne : L ≠ []) (R : X→X→Prop) (hChain : (L++[L.head hne]).IsChain R)
    (z : ZMod n) : R (listCycle n L hL z) (listCycle n L hL (z+1)) := by
  have hv := z.val_lt
  have hA := List.isChain_iff_getElem.mp hChain z.val (by simp; omega)
  rw [List.getElem_append_left (by omega)] at hA
  unfold listCycle
  have he : (z+1).val=if z.val+1=n then 0 else z.val+1 := by
    have hz : z+1=((z.val+1:ℕ):ZMod n) := by simp
    rw [hz]
    split
    · rename_i hh
      rw [hh,ZMod.natCast_self,ZMod.val_zero]
    · apply ZMod.val_natCast_of_lt
      omega
  by_cases hlast : z.val+1=n
  · rw [List.getElem_append_right (by omega)] at hA
    have hd : z.val+1-L.length=0 := by omega
    rw [List.getElem_singleton] at hA
    rw [List.head_eq_getElem_zero hne] at hA
    simpa only [he,if_pos hlast] using hA
  · rw [List.getElem_append_left (by omega)] at hA
    simpa only [he,if_neg hlast] using hA

theorem list_length_card [Fintype X] (L : List X) (hN : L.Nodup)
    (hS : ∀ x, x∈L) : L.length=Fintype.card X := by
  classical
  have hFin : L.toFinset=Finset.univ := by
    ext x
    simp [hS]
  rw [←List.toFinset_card_of_nodup hN,hFin,Finset.card_univ]

theorem cyclic_list_enumeration (n : ℕ) [NeZero n] (L : List X) (hL : L.length=n)
    (hN : L.Nodup) (hS : ∀ x, x∈L) (hne : L ≠ []) (R : X→X→Prop)
    (hChain : (L++[L.head hne]).IsChain R) :
    ∃ C : ZMod n → X, Function.Bijective C  ∧  ∀ z, R (C z) (C (z+1)) :=
  ⟨listCycle n L hL,listCycle_bijective n L hL hN hS,listCycle_next n L hL hne R hChain⟩

/-- Conversely, a bijective cycle enumeration determines a spanning
list, a directed successor and a closed chain in that successor. -/
theorem enumeration_to_list (n : ℕ) [NeZero n] (hn3 : 3 ≤ n) (C : ZMod n→X) (hc : Function.Bijective C)
    (R : X→X→Prop) (hR : ∀ z, R (C z) (C (z+1))) :
    ∃ L : List X, ∃ σ : X→X, ∃ b : X,
      L.Nodup  ∧  (∀ x, x∈L)  ∧  L.head?=some b  ∧ 
      (L++[b]).IsChain (fun x y=>σ x=y) ∧ (∀ x, R x (σ x)) ∧
      (∀ z, σ (C z)=C (z+1)) ∧ (∀ x, σ (σ x)≠x) := by
  classical
  let e := Equiv.ofBijective C hc
  let σ := fun x => C (e.symm x+1)
  let L := List.ofFn (fun i : Fin n => C (i.val:ZMod n))
  have hL : L.length=n := by simp [L]
  have hN : L.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    apply Fin.ext
    have h := congrArg ZMod.val (hc.injective hij)
    simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using h
  have hS : ∀ x, x∈L := by
    intro x
    obtain ⟨z,rfl⟩ := hc.surjective x
    apply List.mem_ofFn.mpr
    exact ⟨⟨z.val,z.val_lt⟩,by simp only [ZMod.natCast_zmod_val]⟩
  have hσ (z : ZMod n) : σ (C z)=C (z+1) := by
    change C (e.symm (e z)+1)=_
    rw [Equiv.symm_apply_apply]
  have hhead : L.head?=some (C 0) := by
    have hn : 0 < n := NeZero.pos n
    have hne : L ≠ [] := List.length_pos_iff.mp (by omega)
    rw [List.head?_eq_some_head hne,List.head_eq_getElem_zero]
    unfold L
    simp
  refine ⟨L,σ,C 0,hN,hS,hhead,?_,?_,hσ,?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hin : i < L.length := by simp at hi; omega
    rw [List.getElem_append_left hin]
    have hget (j : ℕ) (hj : j < L.length) : L[j]=C (j:ZMod n) := by simp [L]
    rw [hget,hσ]
    by_cases hlast : i+1=L.length
    · rw [List.getElem_append_right (by omega),List.getElem_singleton]
      have hc0 : (i:ZMod n)+1=0 := by
        rw [←Nat.cast_one,←Nat.cast_add,hlast,hL,ZMod.natCast_self]
      rw [hc0]
    · rw [List.getElem_append_left (by omega),hget,Nat.cast_add,Nat.cast_one]
  · intro x
    obtain ⟨z,rfl⟩ := hc.surjective x
    rw [hσ]
    exact hR z
  · intro x h
    obtain ⟨z,rfl⟩ := hc.surjective x
    have h2 : σ (σ (C z))=C (z+1+1) :=
      (congrArg σ (hσ z)).trans (hσ (z+1))
    have he := hc.injective (h2.symm.trans h)
    have hz : (2:ZMod n)=0 := by linear_combination he
    have hv := congrArg ZMod.val hz
    have hcast : (2:ZMod n)=((2:ℕ):ZMod n) := by norm_num
    rw [hcast,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
    omega

#print axioms listCycle_bijective
#print axioms listCycle_next
#print axioms list_length_card
#print axioms cyclic_list_enumeration
#print axioms enumeration_to_list
end CompositeCyclicList
