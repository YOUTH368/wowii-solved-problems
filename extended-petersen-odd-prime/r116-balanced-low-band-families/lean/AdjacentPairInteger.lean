/- SPDX-License-Identifier: MIT -/
import AdjacentPairBlock
import Mathlib.Data.Finset.Max

namespace AdjacentPairInteger
open Finset FourDirectionCycle AdjacentPairBlock

theorem sign_abs (a b l : ℕ) : |signInt a b l|=(l:ℤ) := by
  unfold signInt
  split
  · exact abs_of_nonneg (by positivity)
  · rw [abs_neg,abs_of_nonneg (by positivity)]

theorem sign_nonzero (a b l : ℕ) (hl : 1 ≤ l) : signInt a b l≠0 := by
  intro he
  have h:=sign_abs a b l
  rw [he,abs_zero] at h
  omega

theorem distinct_sum_nonzero (a b l r : ℕ) (h : l≠r) :
    signInt a b l+signInt a b r≠0 := by
  intro he
  have hneg : signInt a b l= -signInt a b r := by omega
  have h' := congrArg abs hneg
  rw [abs_neg,sign_abs,sign_abs] at h'
  exact h (by exact_mod_cast h')

theorem sign_bounds (a b l : ℕ) (hab : a+1 < b) (hl : l∈pairSet a b) :
    -(a+b+1:ℤ) ≤ signInt a b l ∧ signInt a b l ≤ (a+b+1:ℤ) := by
  have h:=sign_abs a b l
  rw [abs_eq_max_neg] at h
  simp only [pairSet,mem_insert,mem_singleton] at hl
  have hb : (l:ℤ) ≤ (a+b+1:ℤ) := by rcases hl with h|h|h|h <;> omega
  have h1 : signInt a b l≤max (signInt a b l) (-signInt a b l) := le_max_left _ _
  have h2 : -signInt a b l≤max (signInt a b l) (-signInt a b l) := le_max_right _ _
  omega

theorem pair_sum_bounds (a b l r : ℕ) (hab : a+1 < b)
    (hl : l∈pairSet a b) (hr : r∈pairSet a b) (hne : l≠r) :
    -(a+b+1:ℤ) ≤ signInt a b l+signInt a b r ∧
      signInt a b l+signInt a b r ≤ (a+b+1:ℤ) := by
  have hab' : a≠b := by omega
  have hba : b≠a := by omega
  have hba' : b+1≠a := by omega
  simp only [pairSet,mem_insert,mem_singleton] at hl hr
  rcases hl with rfl|rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl <;>
    simp [signInt,hab',hba,hba'] at * <;> omega

/-- Every pair of walk positions differs by at most the sum of positive
increments. Only single steps, adjacent pair sums and closure are needed. -/
theorem walk_span (x y z w P : ℤ) (hcl : x+y+z+w=0)
    (hx : -P ≤ x ∧ x ≤ P) (hy : -P ≤ y ∧ y ≤ P)
    (hz : -P ≤ z ∧ z ≤ P) (hw : -P ≤ w ∧ w ≤ P)
    (hxy : -P ≤ x+y ∧ x+y ≤ P) (hyz : -P ≤ y+z ∧ y+z ≤ P) :
    ∀ i j : Fin 4,walk x y z i-walk x y z j ≤ P := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [walk] <;> omega

/-- A bounded integer realization for every alternating assignment of
two arbitrary adjacent pairs. This bound enables the adaptive low-band
packing of a completely arbitrary balanced direction subset. -/
theorem bounded_adjacent_cycle (a b : ℕ) (ha : 1 ≤ a) (hab : a+1 < b)
    (d : Bool → Fin 2 → ℕ) (hc : (univ.image (fun p : Bool×Fin 2=>d p.1 p.2))=pairSet a b)
    (hi : Function.Injective (fun p : Bool×Fin 2=>d p.1 p.2)) :
    ∃ f : Fin 4→ℤ,Function.Injective f ∧
      (∀ i,0 ≤ f i ∧ f i ≤ (a+b+1:ℤ)) ∧
      ∀ c i, |f (start c i+1)-f (start c i)|=(d c i:ℤ) := by
  let x := signInt a b (d false 0)
  let y := signInt a b (d true 0)
  let z := signInt a b (d false 1)
  let w := signInt a b (d true 1)
  let P : ℤ := a+b+1
  have hcl : x+y+z+w=0 := signed_sum_integer a b hab d hc hi
  have hm (c : Bool) (i : Fin 2) : d c i∈pairSet a b := by
    rw [←hc]
    exact mem_image.mpr ⟨(c,i),mem_univ _,rfl⟩
  have hpos (c : Bool) (i : Fin 2) : 1 ≤ d c i := by
    have hd:=hm c i
    simp only [pairSet,mem_insert,mem_singleton] at hd
    rcases hd with hd|hd|hd|hd <;> omega
  have hne (p q : Bool×Fin 2) (hpq : p≠q) : d p.1 p.2≠d q.1 q.2 :=
    fun he=>hpq (hi he)
  have hI : Function.Injective (walk x y z) :=
    walk_injective _ _ _ _ hcl
      (sign_nonzero a b _ (hpos false 0)) (sign_nonzero a b _ (hpos true 0))
      (sign_nonzero a b _ (hpos false 1)) (sign_nonzero a b _ (hpos true 1))
      (distinct_sum_nonzero _ _ _ _ (hne (false,0) (true,0) (by decide)))
      (distinct_sum_nonzero _ _ _ _ (hne (true,0) (false,1) (by decide)))
  have hspan : ∀ i j,walk x y z i-walk x y z j≤P :=
    walk_span _ _ _ _ _ hcl
      (sign_bounds a b _ hab (hm false 0)) (sign_bounds a b _ hab (hm true 0))
      (sign_bounds a b _ hab (hm false 1)) (sign_bounds a b _ hab (hm true 1))
      (pair_sum_bounds a b _ _ hab (hm false 0) (hm true 0) (hne (false,0) (true,0) (by decide)))
      (pair_sum_bounds a b _ _ hab (hm true 0) (hm false 1) (hne (true,0) (false,1) (by decide)))
  let U : Finset ℤ := univ.image (walk x y z)
  have hU : U.Nonempty := ⟨walk x y z 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  let q := U.min' hU
  have hq : q∈U := U.min'_mem hU
  obtain ⟨j,_,hj⟩:=mem_image.mp hq
  let f := translate4 (walk x y z) (-q)
  refine ⟨f,translate4_injective _ hI _,?_,?_⟩
  · intro i
    have hiQ : walk x y z i∈U := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hmin : q≤walk x y z i := U.min'_le _ hiQ
    have hb := hspan i j
    change 0≤ -q+walk x y z i ∧ -q+walk x y z i≤P
    omega
  · intro c i
    unfold f
    rw [translate4_step,walk_step _ _ _ _ hcl]
    have he : steps x y z w (start c i)=signInt a b (d c i) := by
      cases c <;> fin_cases i <;> rfl
    rw [he,sign_abs]

#print axioms sign_abs
#print axioms sign_nonzero
#print axioms distinct_sum_nonzero
#print axioms sign_bounds
#print axioms pair_sum_bounds
#print axioms walk_span
#print axioms bounded_adjacent_cycle
end AdjacentPairInteger
