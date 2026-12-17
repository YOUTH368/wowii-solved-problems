import H32Numeric

namespace Wowii384b.Marking
open Finset

def h32FrontIndex (n : H32Near) : Fin 7 :=
  match ((List.finRange 6).filter (fun i=> !n i)).getLast? with
  | none => 0
  | some i => ⟨i.val+1,by have := i.isLt; omega⟩

theorem h32_front_index_good : ∀ (n : H32Near),
    (∀ i, h32Front (h32FrontIndex n) i=true → n i=true) ∧
    h32Front (h32FrontIndex n) 5 = n 5 ∧
    ∀ (m : Fin 4),
      max35Allowed (max35Mask m) (h32NearMask n) (h32Pick (h32FrontIndex n) m).a ∧
      max35Allowed (max35Mask m) (h32NearMask n) (h32Pick (h32FrontIndex n) m).b := by
  decide +kernel

theorem h32_nom_bounds : ∀ (m : Fin 4) (n : H32Near) (i : Fin 32),
    3≤h32Nom (max35Mask m) n i.val ∧ h32Nom (max35Mask m) n i.val≤11 := by
  decide +kernel

theorem h32_eff_bounds (r : H31Case) (m : Fin 4) (n : H32Near) (i : Fin 32)
    (a b : Fin 3) (x : Fin 3) (y z : Bool) (hxy : x=0 ∨ y=false) :
    1≤h32Eff r i.val (h32Nom (max35Mask m) n i.val) a b x y z ∧
      h32Eff r i.val (h32Nom (max35Mask m) n i.val) a b x y z≤12 := by
  have hNom := h32_nom_bounds m n i
  have hRole : ∀ (a : Fin 8) (s : Fin 3), h32RoleDeg a s≤11 := by decide +kernel
  have hLow : ∀ (i : Fin 32) (x : Fin 3) (y z : Bool), x=0 ∨ y=false →
      h32LowDegree (if i.val=31 then 1 else i.val+2) (h32X x y) (if z then 1 else 0)≤12 := by decide +kernel
  let E := max (max (h32Nom (max35Mask m) n i.val) (max (h32RoleDeg r.a a) (h32RoleDeg r.b b)))
    (h32LowDegree (if i.val=31 then 1 else i.val+2) (h32X x y) (if z then 1 else 0))
  have hE : 3≤E := hNom.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hU : E≤12 := max_le
    (max_le (hNom.2.trans (by decide)) (max_le ((hRole _ _).trans (by decide)) ((hRole _ _).trans (by decide))))
    (hLow i x y z hxy)
  have hA : (if a=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
  have hB : (if b=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
  change 1≤E-((if a=2 then 1 else 0)+(if b=2 then 1 else 0)) ∧
    E-((if a=2 then 1 else 0)+(if b=2 then 1 else 0))≤12
  exact ⟨by omega,(Nat.sub_le _ _).trans hU⟩

theorem h32_nom_mono (m : Caps39) (n q : H32Near) (i : ℕ)
    (h : ∀ j, n j=true → q j=true) (h5 : n 5=q 5) : h32Nom m n i≤h32Nom m q i := by
  unfold h32Nom
  by_cases hi : i=31
  · rw [if_pos hi,if_pos hi,h5]
  · rw [if_neg hi,if_neg hi]
    split
    · rename_i hE
      have hQ : i=30 ∨ (List.finRange 6).any (fun j=>decide (h32NearRank j=i) && q j) := by
        rcases hE with h1 | hE
        · exact Or.inl h1
        · obtain ⟨j,hj,h1⟩ := List.any_eq_true.mp hE
          simp only [Bool.and_eq_true] at h1
          exact Or.inr ((List.any_eq_true.mpr ⟨j,hj,by simp only [Bool.and_eq_true]; exact ⟨h1.1,h j h1.2⟩⟩))
      rw [if_pos hQ]
    · simp only [Nat.add_zero,Nat.le_add_right]

theorem h32_eff_mono (r : H31Case) (i x y : ℕ) (a b : Fin 3) (A : Fin 3) (B Z : Bool)
    (h : x≤y) : h32Eff r i x a b A B Z≤h32Eff r i y a b A B Z :=
    Nat.sub_le_sub_right (max_le_max_right _ (max_le_max_right _ h)) _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem h32_score_rows_mono :
    ∀ (p k : Fin 3) (x y : Fin 12) (g : Fin 3) (b : Bool), x ≤ y →
      h32Score (p.val+30) (k.val+18) (x.val+1) g.val b ≤
      h32Score (p.val+30) (k.val+18) (y.val+1) g.val b := by
  decide +kernel

theorem h32_score_mono (p k x y g : ℕ) (b : Bool)
    (hp : 30≤p ∧ p≤32) (hk : 18≤k ∧ k≤20) (hx : 1≤x) (hy : y≤12) (hxy : x≤y) :
    h32Score p k x g b≤h32Score p k y g b := by
  have h := h32_score_rows_mono (⟨p-30,by omega⟩ : Fin 3) ⟨k-18,by omega⟩
    ⟨x-1,by omega⟩ ⟨y-1,by omega⟩ ⟨min g 2,by omega⟩ b (by change x-1≤y-1; omega)
  dsimp only at h
  rw [show p-30+30=p by omega,show k-18+18=k by omega,show x-1+1=x by omega,show y-1+1=y by omega] at h
  by_cases hg : 2≤g
  · rw [show min g 2=2 by omega] at h
    simp only [h32Score,if_pos hg]
    exact h
  · rwa [show min g 2=g by omega] at h

private theorem h32_fold_min_mono {α : Type*} (l : List α) (f g : α → ℤ) (a b : ℤ)
    (h : ∀ i∈l,f i≤g i) (hab : a≤b) : (l.map f).foldl min a≤(l.map g).foldl min b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons i l ih =>
    exact ih _ _ (fun j hj=>h j (List.mem_cons_of_mem _ hj)) (min_le_min hab (h i (by simp)))

theorem h32_floor_mono (r : H31Case) (m : Fin 4) (n q : H32Near) (pair : Bool) (i : Fin 32)
    (h : ∀ j, n j=true → q j=true) (h5 : n 5=q 5) (hk : 18≤r.k ∧ r.k≤20) :
    h32Floor r (max35Mask m) n pair i.val≤h32Floor r (max35Mask m) q pair i.val := by
  unfold h32Floor
  apply h32_fold_min_mono
  · rintro ⟨u,v,x,y,z⟩ hm
    have hh := (List.mem_filter.mp hm).2
    have hxy : x=0 ∨ y=false := by
      by_cases hp : pair = true
      · left
        change (h32Status r.a i.val u && h32Status r.b i.val v && (if pair then decide (x=0) else (decide (x.val≤1) && !y)))=true at hh
        simp only [hp,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
        exact hh.2
      · right
        change (h32Status r.a i.val u && h32Status r.b i.val v && (if pair then decide (x=0) else (decide (x.val≤1) && !y)))=true at hh
        simp only [hp,Bool.and_eq_true] at hh
        cases y <;> simp_all
    have hp : 30≤h32P r ∧ h32P r≤32 := by
      unfold h32P
      split <;> split <;> omega
    have hMon := h32_eff_mono r i.val _ _ u v x y z (h32_nom_mono (max35Mask m) n q i.val h h5)
    apply sub_le_sub_right
    exact_mod_cast h32_score_mono (h32P r) r.k _ _ _ _ hp hk
      (h32_eff_bounds r m n i u v x y z hxy).1 (h32_eff_bounds r m q i u v x y z hxy).2 hMon
  · rfl

private theorem h32_list_sum_mono {α : Type*} (l : List α) (f g : α → ℤ) (h : ∀ i∈l,f i≤g i) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    exact add_le_add (h x (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem h32_floors_mono (r : H31Case) (m : Fin 4) (n q : H32Near) (pair : Bool)
    (h : ∀ j, n j=true → q j=true) (h5 : n 5=q 5) (hk : 18≤r.k ∧ r.k≤20) :
    h32FloorSum r (max35Mask m) n pair ≤ h32FloorSum r (max35Mask m) q pair := by
  unfold h32FloorSum
  apply h32_list_sum_mono
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i=max35Rank r.a ∨ i=max35Rank r.b
  · simp only [if_pos h0,le_refl]
  · simpa only [if_neg h0] using h32_floor_mono r m n q pair ⟨i,hi'⟩ h h5 hk

theorem h32_exact_for_actual (m : Fin 4) (n : H32Near) :
    h32Valid (h32Pick (h32FrontIndex n) m) (max35Mask m) n false := by
  obtain ⟨hN,h5,hAllowed⟩ := h32_front_index_good n
  obtain ⟨_,_,hC,hk,hBa,hBb,hScore⟩ := h32_exact_numeric (h32FrontIndex n) m
  have hMono := h32_floors_mono _ m (h32Front (h32FrontIndex n)) n false hN h5 hk
  exact ⟨(hAllowed m).1,(hAllowed m).2,hC,hk,hBa,hBb,
    hScore.trans_le (add_le_add (add_le_add (add_le_add (add_le_add hMono le_rfl) le_rfl) le_rfl) le_rfl)⟩

#print axioms h32_exact_for_actual
end Wowii384b.Marking

