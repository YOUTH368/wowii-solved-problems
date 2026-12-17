import H32AggregateRoles

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H32Profile G} {r : H31Case}
variable {u : H32Cone G d r.a} {v : H32Cone G d r.b}
namespace H32Frame

noncomputable def idx (w : V) : Fin 32 :=
  if h : w∈highVertices G then d.e.symm ⟨w,h⟩ else 0

private theorem range_list_total_int (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

theorem base_total (F : H32Frame u v) :
    ∑ w∈F.P,h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val =
      h32FloorSum r (max35Mask d.m) d.near false := by
  classical
  let H := highVertices G
  let f (w : V) := if w∈F.C then (0:ℤ) else h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val
  have hU : F.P∪F.C=H := sdiff_union_of_subset F.C_high
  have hP : ∑ w∈F.P,f w=∑ w∈F.P,h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w∈F.C,f w=0 := sum_eq_zero (fun _ h => if_pos h)
  have hA : (∑ w∈H,f w) = ∑ w∈F.P,h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val := by
    rw [←hU,sum_union F.PC,hP,hC,add_zero]
  rw [←hA,h32FloorSum,range_list_total_int,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv d.e.symm
  intro w
  have hAt := F.mem_C (c:=w.val)
  have he := congrArg Subtype.val (d.e.apply_symm_apply w)
  have hRanks : w.val∈F.C ↔ (d.e.symm w).val=max35Rank r.a ∨ (d.e.symm w).val=max35Rank r.b := by
    rw [hAt,←he,u.marks_rank,v.marks_rank]
  simp only [f,idx,dif_pos (show w.val∈highVertices G from w.prop),hRanks]

theorem weighted_high (F : H32Frame u v)
    (hk : 18≤r.k ∧ r.k≤20)
    (hBa : r.ba≤0) (hBb : r.bb≤0) :
    h32FloorSum r (max35Mask d.m) d.near false +
      h32CountBase r false ≤ (↑(∑ w∈F.P,F.marginal w):ℤ) := by
  classical
  let roles (i : Fin 6) := ![u.activeNbrs,u.bad,v.activeNbrs,v.bad,
    cutNbrs G F.low.x,cutNbrs G F.low.z] i
  let price (i : Fin 6) : ℤ := ![r.pa,r.ba,r.pb,r.bb,r.px,r.pz] i
  let goal (i : Fin 6) : ℤ := ![
    (max35Deg r.a:ℤ)*r.pa,((2*max35Defect r.a : ℕ):ℤ)*r.ba,
    (max35Deg r.b:ℤ)*r.pb,((2*max35Defect r.b : ℕ):ℤ)*r.bb,
    2*r.px,r.pz] i
  have huMark : u.marks⊆F.C := fun _ h=>F.mem_C.mpr (Or.inl h)
  have hvMark : v.marks⊆F.C := fun _ h=>F.mem_C.mpr (Or.inr h)
  have hR : ∀ i, roles i⊆F.P := by
    intro i
    fin_cases i
    exacts [H32Cone.activeNbrs_pool F u huMark,H32Cone.bad_pool F u huMark,H32Cone.activeNbrs_pool F v hvMark,H32Cone.bad_pool F v hvMark,
      F.singletonRoleX_sub,F.leafRole_sub]
  have hCount (i : Fin 6) : goal i≤((roles i).card : ℤ)*price i := by
    fin_cases i
    · change (max35Deg r.a:ℤ)*r.pa≤(u.activeNbrs.card:ℤ)*r.pa
      rw [u.activeNbrs_card]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast u.bad_bound) hBa
    · change (max35Deg r.b:ℤ)*r.pb≤(v.activeNbrs.card:ℤ)*r.pb
      rw [v.activeNbrs_card]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast v.bad_bound) hBb
    · change 2*r.px≤((cutNbrs G F.low.x).card:ℤ)*r.px
      rw [F.low.xDeg]
      exact le_rfl
    · change r.pz≤((cutNbrs G F.low.z).card:ℤ)*r.pz
      simp [F.low.zNbrs]
  have hRole (w : V) :
      (∑ i : Fin 6, if w∈roles i then price i else 0) =
        h32Price r (u.status w) (v.status w) (F.low.lowSingleCount w) false (F.low.leafSupport w) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,roles,price,Matrix.cons_val_zero,Matrix.cons_val_succ,
      add_zero,h32Price,←u.activeNbrs_iff,←v.activeNbrs_iff,←u.bad_iff,←v.bad_iff,
      Low32Shape.leafSupport,decide_eq_true_eq,if_false,Bool.false_eq_true,Low32Shape.lowSingleCount]
    by_cases hX : w∈cutNbrs G F.low.x <;> by_cases hZ : w∈cutNbrs G F.low.z <;>
      simp [hX,hZ,add_assoc]
  have hFloor (w : V) (hw : w∈F.P) :
      h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val+
        (∑ i : Fin 6, if w∈roles i then price i else 0)≤(F.marginal w:ℤ) := by
    have hI : (d.e (idx (d:=d) w)).val=w := by
      simp only [idx,dif_pos (mem_sdiff.mp hw).1,Equiv.apply_symm_apply]
    have hW : (d.e (idx (d:=d) w)).val∈F.P := hI.symm ▸ hw
    have h := F.exact_rank hk (idx (d:=d) w) hW
    dsimp only at h
    rw [hI] at h
    rw [hRole w]
    exact h
  have h := affine_score_sum F.P roles price goal
    (fun w=>h32Floor r (max35Mask d.m) d.near false (idx (d:=d) w).val) F.marginal hR hCount hFloor
  rw [F.base_total] at h
  have he : (∑ i : Fin 6,goal i)=h32CountBase r false := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,goal,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,
      h32CountBase,Bool.false_eq_true,if_false,add_assoc]
  rwa [he] at h

end H32Frame
end Wowii384b.Kernel

