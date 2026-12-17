import T31Exact

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {r : H31Case}
variable {u : T31Cone G d r.a}
namespace T31Frame

noncomputable def idx (_F : T31Frame u) (w : V) : Fin (t31H extra) :=
  if h : w∈highVertices G then d.e.symm ⟨w,h⟩ else ⟨0,by cases extra <;> decide⟩

private theorem range_list_total_int (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

theorem base_total (F : T31Frame u) :
    ∑ w∈F.P,t31Floor extra d.upper r d.near (F.idx w).val =
      t31FloorSum extra d.upper r d.near := by
  classical
  let H := highVertices G
  let f (w : V) := if w∈F.C then (0:ℤ) else t31Floor extra d.upper r d.near (F.idx w).val
  have hU : F.P∪F.C=H := sdiff_union_of_subset F.C_high
  have hP : ∑ w∈F.P,f w=∑ w∈F.P,t31Floor extra d.upper r d.near (F.idx w).val :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w∈F.C,f w=0 := sum_eq_zero (fun _ h => if_pos h)
  have hA : (∑ w∈H,f w) = ∑ w∈F.P,t31Floor extra d.upper r d.near (F.idx w).val := by
    rw [←hU,sum_union F.PC,hP,hC,add_zero]
  rw [←hA,t31FloorSum,range_list_total_int,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv d.e.symm
  intro w
  have he := congrArg Subtype.val (d.e.apply_symm_apply w)
  have hRanks : w.val∈F.C ↔ (d.e.symm w).val=max35Rank r.a := by
    change w.val∈u.marks ↔ _
    rw [←he,u.marks_rank]
  simp only [f,idx,dif_pos (show w.val∈highVertices G from w.prop),hRanks]

noncomputable def active (_ : T31Frame u) := if r.a=0 then ∅ else cutNbrs G u.c

theorem active_iff (F : T31Frame u) (w : V) : w∈F.active ↔ u.status w≠0 := by
  rw [u.status_nbr_iff w]
  by_cases h : r.a=0 <;> simp [active,h]

theorem active_sub (F : T31Frame u) : F.active⊆F.P := by
  by_cases ha : r.a=0
  · simp [active,ha]
  · simpa only [active,if_neg ha] using F.center_neighbors (F.mark_present ha)

theorem active_card (F : T31Frame u) : F.active.card=max35Deg r.a := by
  by_cases ha : r.a=0
  · simp [active,ha,max35Deg]
  · simpa only [active,if_neg ha] using u.degree ha

theorem bad_sub (F : T31Frame u) : u.bad⊆F.P := by
  intro w h
  apply F.active_sub
  rw [F.active_iff]
  have hh := (u.bad_iff _).mpr h
  rw [hh]
  decide

theorem weighted_high (F : T31Frame u)
    (hTrue : r.a=0 ∨ max35Defect r.a≠0 ∨ extra=false)
    (hInject : extra=false → Set.InjOn (triangleCount G) (highVertices G:Set V))
    (hk : 16≤r.k ∧ r.k≤18) (hBa : r.ba≤0) :
    t31FloorSum extra d.upper r d.near + t31CountBase r ≤ (↑(∑ w∈F.P,F.marginal w):ℤ) := by
  classical
  let roles (i : Fin 3) := ![F.active,u.bad,cutNbrs G F.z] i
  let price (i : Fin 3) : ℤ := ![r.pa,r.ba,r.pz] i
  let goal (i : Fin 3) : ℤ := ![(max35Deg r.a:ℤ)*r.pa,((2*max35Defect r.a : ℕ):ℤ)*r.ba,r.pz] i
  have hR : ∀ i, roles i⊆F.P := by
    intro i
    fin_cases i
    exacts [F.active_sub,F.bad_sub,F.leafRole_sub]
  have hCount (i : Fin 3) : goal i≤((roles i).card : ℤ)*price i := by
    fin_cases i
    · change (max35Deg r.a:ℤ)*r.pa≤(F.active.card:ℤ)*r.pa
      rw [F.active_card]
    · exact mul_le_mul_of_nonpos_right (by exact_mod_cast u.bad_bound) hBa
    · change r.pz≤((cutNbrs G F.z).card:ℤ)*r.pz
      simp [F.zNbrs]
  have hRole (w : V) :
      (∑ i : Fin 3, if w∈roles i then price i else 0) = t31Price r (u.status w) (F.leaf w) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,roles,price,Matrix.cons_val_zero,Matrix.cons_val_succ,
      add_zero,t31Price,F.active_iff,←u.bad_iff,leaf,decide_eq_true_eq,add_assoc]
    rfl
  have hFloor (w : V) (hw : w∈F.P) :
      t31Floor extra d.upper r d.near (F.idx w).val+
        (∑ i : Fin 3, if w∈roles i then price i else 0)≤(F.marginal w:ℤ) := by
    have hI : (d.e (F.idx w)).val=w := by
      simp only [idx,dif_pos (mem_sdiff.mp hw).1,Equiv.apply_symm_apply]
    have hW : (d.e (F.idx w)).val∈F.P := hI.symm ▸ hw
    have h := F.exact_rank hTrue hInject hk (F.idx w) hW
    dsimp only at h
    rw [hI] at h
    rw [hRole w]
    exact h
  have h := affine_score_sum F.P roles price goal
    (fun w=>t31Floor extra d.upper r d.near (F.idx w).val) F.marginal hR hCount hFloor
  rw [F.base_total] at h
  have he : (∑ i : Fin 3,goal i)=t31CountBase r := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,goal,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,
      t31CountBase,add_assoc]
  rwa [he] at h

end T31Frame
end Wowii384b.Kernel

