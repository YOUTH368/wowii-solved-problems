import Max35SlotActual

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Max35Profile G} {r : Max35Case}
variable {u : Max35Cone G d r.a} {v : Max35Cone G d r.b}
namespace Max35Frame

noncomputable def idx (w : V) : Fin 33 :=
  if h : w∈highVertices G then d.e.symm ⟨w,h⟩ else 0

private theorem range_list_total_int (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

theorem base_total (F : Max35Frame u v) :
    ∑ w∈F.P,max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val =
      max35FloorSum r (max35Mask d.m) d.near := by
  classical
  let H := highVertices G
  let f (w : V) := if w∈F.C then (0:ℤ) else max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val
  have hU : F.P∪F.C=H := sdiff_union_of_subset F.C_high
  have hP : ∑ w∈F.P,f w=∑ w∈F.P,max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w∈F.C,f w=0 := sum_eq_zero (fun _ h => if_pos h)
  have hA : (∑ w∈H,f w) = ∑ w∈F.P,max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val := by
    rw [←hU,sum_union F.PC,hP,hC,add_zero]
  rw [←hA,max35FloorSum,range_list_total_int,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv d.e.symm
  intro w
  have hAt := F.mem_C (c:=w.val)
  have he := congrArg Subtype.val (d.e.apply_symm_apply w)
  have hRanks : w.val∈F.C ↔ (d.e.symm w).val=max35Rank r.a ∨ (d.e.symm w).val=max35Rank r.b := by
    rw [hAt,←he,u.marks_rank,v.marks_rank]
  simp only [f,idx,dif_pos (show w.val∈highVertices G from w.prop),hRanks]

noncomputable def marginal (F : Max35Frame u v) (w : V) : ℕ :=
  ((F.P.powersetCard r.k).filter (fun K => w∈alwaysOmit (cutNbrs G) F.L F.C K)).card

theorem weighted_high (F : Max35Frame u v) (hV : Fintype.card V=35)
    (hInj : Function.Injective (triangleCount G)) (hk : 19≤r.k ∧ r.k≤21)
    (hsigns : 0≤r.ga ∧ r.ba≤0 ∧ 0≤r.gb ∧ r.bb≤0) :
    max35FloorSum r (max35Mask d.m) d.near + max35CountBase r≤(↑(∑ w∈F.P,F.marginal w):ℤ) := by
  classical
  let roles (i : Fin 6) := ![u.good,u.bad,v.good,v.bad,cutNbrs G F.x,cutNbrs G F.z] i
  let price (i : Fin 6) : ℤ := ![r.ga,r.ba,r.gb,r.bb,r.px,r.pz] i
  let goal (i : Fin 6) : ℤ := ![
    ((max35Deg r.a-2*max35Defect r.a : ℕ):ℤ)*r.ga,
    ((2*max35Defect r.a : ℕ):ℤ)*r.ba,
    ((max35Deg r.b-2*max35Defect r.b : ℕ):ℤ)*r.gb,
    ((2*max35Defect r.b : ℕ):ℤ)*r.bb,2*r.px,r.pz] i
  have huG : u.good⊆F.P := fun w hw =>
    F.center_neighbors (F.mem_C.mpr (Or.inl (u.present (u.good_neighbor hw).1))) (u.good_neighbor hw).2.1
  have huB : u.bad⊆F.P := fun w hw =>
    F.center_neighbors (F.mem_C.mpr (Or.inl (u.present (u.bad_neighbor hw).1))) (u.bad_neighbor hw).2.1
  have hvG : v.good⊆F.P := fun w hw =>
    F.center_neighbors (F.mem_C.mpr (Or.inr (v.present (v.good_neighbor hw).1))) (v.good_neighbor hw).2.1
  have hvB : v.bad⊆F.P := fun w hw =>
    F.center_neighbors (F.mem_C.mpr (Or.inr (v.present (v.bad_neighbor hw).1))) (v.bad_neighbor hw).2.1
  have hR : ∀ i, roles i⊆F.P := by
    intro i
    fin_cases i
    exacts [huG,huB,hvG,hvB,F.low_neighbors _ (Or.inl rfl),F.low_neighbors _ (Or.inr rfl)]
  have hCount (i : Fin 6) : goal i≤((roles i).card : ℤ)*price i := by
    fin_cases i
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.good_bound) hsigns.1
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast u.bad_bound) hsigns.2.1
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast v.good_bound) hsigns.2.2.1
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast v.bad_bound) hsigns.2.2.2
    · change 2*r.px≤((cutNbrs G F.x).card:ℤ)*r.px
      rw [F.xdeg]
      exact le_rfl
    · change r.pz≤((cutNbrs G F.z).card:ℤ)*r.pz
      simp [F.zdeg]
  have hRole (w : V) :
      (∑ i : Fin 6, if w∈roles i then price i else 0) =
        max35Price r (u.status w) (v.status w)
          (decide (w∈cutNbrs G F.x)) (decide (w∈cutNbrs G F.z)) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,roles,price,Matrix.cons_val_zero,Matrix.cons_val_succ,
      add_zero,max35Price,u.good_iff,u.bad_iff,v.good_iff,v.bad_iff,decide_eq_true_eq]
    by_cases h1 : w∈u.good <;> by_cases h2 : w∈u.bad <;>
      by_cases h3 : w∈v.good <;> by_cases h4 : w∈v.bad
    all_goals first | exact (Finset.disjoint_left.mp u.good_bad_disjoint h1 h2).elim |
      exact (Finset.disjoint_left.mp v.good_bad_disjoint h3 h4).elim |
      simp [h1,h2,h3,h4,add_assoc]
    all_goals by_cases hx : (w∈cutNbrs G F.x) <;>
      by_cases hz : (w∈cutNbrs G F.z) <;> simp [hx,hz]
  have hFloor (w : V) (hw : w∈F.P) :
      max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val+
        (∑ i : Fin 6, if w∈roles i then price i else 0)≤(F.marginal w:ℤ) := by
    have hI : (d.e (idx (d:=d) w)).val=w := by
      simp only [idx,dif_pos (mem_sdiff.mp hw).1,Equiv.apply_symm_apply]
    have hW : (d.e (idx (d:=d) w)).val∈F.P := hI.symm ▸ hw
    have h := F.exact_rank_score r rfl rfl hV hInj hk (idx (d:=d) w) hW
    dsimp only at h
    rw [hI] at h
    rw [hRole]
    exact h
  have h := affine_score_sum F.P roles price goal
    (fun w=>max35Floor r (max35Mask d.m) d.near (idx (d:=d) w).val) F.marginal hR hCount hFloor
  rw [F.base_total] at h
  have he : (∑ i : Fin 6,goal i)=max35CountBase r := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,goal,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,
      max35CountBase,add_assoc]
  rwa [he] at h

end Max35Frame
end Wowii384b.Kernel

