import H31AggregateRoles

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {r : H31Case}
variable {u : H31Cone G d r.a} {v : H31Cone G d r.b}
namespace H31Frame

noncomputable def idx (w : V) : Fin 31 :=
  if h : w∈highVertices G then d.e.symm ⟨w,h⟩ else 0

private theorem range_list_total_int (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

theorem base_total (F : H31Frame u v) :
    ∑ w∈F.P,h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val =
      h31FloorSum r (max35Mask d.m) d.near F.low.pair := by
  classical
  let H := highVertices G
  let f (w : V) := if w∈F.C then (0:ℤ) else h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val
  have hU : F.P∪F.C=H := sdiff_union_of_subset F.C_high
  have hP : ∑ w∈F.P,f w=∑ w∈F.P,h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w∈F.C,f w=0 := sum_eq_zero (fun _ h => if_pos h)
  have hA : (∑ w∈H,f w) = ∑ w∈F.P,h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val := by
    rw [←hU,sum_union F.PC,hP,hC,add_zero]
  rw [←hA,h31FloorSum,range_list_total_int,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv d.e.symm
  intro w
  have hAt := F.mem_C (c:=w.val)
  have he := congrArg Subtype.val (d.e.apply_symm_apply w)
  have hRanks : w.val∈F.C ↔ (d.e.symm w).val=max35Rank r.a ∨ (d.e.symm w).val=max35Rank r.b := by
    rw [hAt,←he,u.marks_rank,v.marks_rank]
  simp only [f,idx,dif_pos (show w.val∈highVertices G from w.prop),hRanks]

theorem weighted_high (F : H31Frame u v)
    (hInj : Set.InjOn (triangleCount G) (highVertices G:Set V)) (hk : 17≤r.k ∧ r.k≤19)
    (hBa : r.ba≤0) (hBb : r.bb≤0) :
    h31FloorSum r (max35Mask d.m) d.near F.low.pair +
      h31CountBase r F.low.pair ≤ (↑(∑ w∈F.P,F.marginal w):ℤ) := by
  classical
  let roles (i : Fin 8) := ![u.activeNbrs,u.bad,v.activeNbrs,v.bad,
    F.singletonRoleX,F.singletonRoleY,F.pairRole,cutNbrs G F.low.z] i
  let price (i : Fin 8) : ℤ := ![r.pa,r.ba,r.pb,r.bb,r.px,r.px,r.py,r.pz] i
  let goal (i : Fin 8) : ℤ := ![
    (max35Deg r.a:ℤ)*r.pa,((2*max35Defect r.a : ℕ):ℤ)*r.ba,
    (max35Deg r.b:ℤ)*r.pb,((2*max35Defect r.b : ℕ):ℤ)*r.bb,
    (if F.low.pair then 0 else 2)*r.px,(if F.low.pair then 0 else 2)*r.px,
    (if F.low.pair then 1 else 0)*r.py,r.pz] i
  have huMark : u.marks⊆F.C := fun _ h=>F.mem_C.mpr (Or.inl h)
  have hvMark : v.marks⊆F.C := fun _ h=>F.mem_C.mpr (Or.inr h)
  have hR : ∀ i, roles i⊆F.P := by
    intro i
    fin_cases i
    exacts [H31Cone.activeNbrs_pool F u huMark,H31Cone.bad_pool F u huMark,H31Cone.activeNbrs_pool F v hvMark,H31Cone.bad_pool F v hvMark,
      F.singletonRoleX_sub,F.singletonRoleY_sub,F.pairRole_sub,F.leafRole_sub]
  have hCount (i : Fin 8) : goal i≤((roles i).card : ℤ)*price i := by
    fin_cases i
    · change (max35Deg r.a:ℤ)*r.pa≤(u.activeNbrs.card:ℤ)*r.pa
      rw [u.activeNbrs_card]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast u.bad_bound) hBa
    · change (max35Deg r.b:ℤ)*r.pb≤(v.activeNbrs.card:ℤ)*r.pb
      rw [v.activeNbrs_card]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast v.bad_bound) hBb
    · change (if F.low.pair then 0 else 2)*r.px≤(F.singletonRoleX.card:ℤ)*r.px
      rw [F.singletonRoleX_card]
      cases F.low.pair <;> exact le_rfl
    · change (if F.low.pair then 0 else 2)*r.px≤(F.singletonRoleY.card:ℤ)*r.px
      rw [F.singletonRoleY_card]
      cases F.low.pair <;> exact le_rfl
    · change (if F.low.pair then 1 else 0)*r.py≤(F.pairRole.card:ℤ)*r.py
      rw [F.pairRole_card]
      cases F.low.pair <;> exact le_rfl
    · change r.pz≤((cutNbrs G F.low.z).card:ℤ)*r.pz
      simp [F.low.zNbrs]
  have hRole (w : V) (hw : w∈F.P) :
      (∑ i : Fin 8, if w∈roles i then price i else 0) =
        h31Price r (u.status w) (v.status w)
          (F.low.lowSingleCount w) (F.low.lowPairSupport w) (F.low.leafSupport w) := by
    have hx := F.singletonRole_weight w
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,roles,price,Matrix.cons_val_zero,Matrix.cons_val_succ,
      add_zero,h31Price,←u.activeNbrs_iff,←v.activeNbrs_iff,←u.bad_iff,←v.bad_iff,F.pairRole_iff hw,
      Low31Shape.leafSupport,decide_eq_true_eq]
    rw [←hx]
    by_cases hX : w∈F.singletonRoleX <;> by_cases hY : w∈F.singletonRoleY <;>
      by_cases hZ : w∈cutNbrs G F.low.z <;> simp [hX,hY,hZ,add_assoc]
  have hFloor (w : V) (hw : w∈F.P) :
      h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val+
        (∑ i : Fin 8, if w∈roles i then price i else 0)≤(F.marginal w:ℤ) := by
    have hI : (d.e (idx (d:=d) w)).val=w := by
      simp only [idx,dif_pos (mem_sdiff.mp hw).1,Equiv.apply_symm_apply]
    have hW : (d.e (idx (d:=d) w)).val∈F.P := hI.symm ▸ hw
    have h := F.exact_rank hInj hk (idx (d:=d) w) hW
    dsimp only at h
    rw [hI] at h
    rw [hRole w hw]
    exact h
  have h := affine_score_sum F.P roles price goal
    (fun w=>h31Floor r (max35Mask d.m) d.near F.low.pair (idx (d:=d) w).val) F.marginal hR hCount hFloor
  rw [F.base_total] at h
  have he : (∑ i : Fin 8,goal i)=h31CountBase r F.low.pair := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,goal,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,
      h31CountBase]
    cases F.low.pair <;> simp <;> omega
  rwa [he] at h

end H31Frame
end Wowii384b.Kernel

