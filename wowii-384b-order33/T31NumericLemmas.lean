import T31Numeric

namespace Wowii384b.Marking
open Finset

theorem t31_front_index_good : ∀ (n : H31Near),
    (∀ i, h31Front (h31FrontIndex n) i=true → n i=true) ∧
    ∀ (extra upper : Bool), (extra=true → upper=true) →
      max35Allowed (nearCapMask upper) (h31NearMask n) (t31Pick extra upper (h31FrontIndex n)).a := by
  decide +kernel

theorem t31_nom_bounds : ∀ (upper : Bool) (n : H31Near) (i : Fin 30),
    3≤t31Nom upper n i.val ∧ t31Nom upper n i.val≤11 := by decide +kernel

theorem t31_eff_bounds (r : H31Case) (upper : Bool) (n : H31Near) (i : Fin 30)
    (s : Fin 3) (z : Bool) :
    1≤t31Eff r i.val (t31Nom upper n i.val) s z ∧ t31Eff r i.val (t31Nom upper n i.val) s z≤12 := by
  have hNom := t31_nom_bounds upper n i
  have hRole : ∀ (a : Fin 8) (s : Fin 3), max35RoleDeg a s≤11 := by decide +kernel
  have hLow : ∀ (i : Fin 30) (z : Bool),
      h31LowDegree (if i.val=29 then 1 else i.val+2) 0 (if z then 1 else 0)≤12 := by decide +kernel
  let E := max (max (t31Nom upper n i.val) (max35RoleDeg r.a s))
    (h31LowDegree (if i.val=29 then 1 else i.val+2) 0 (if z then 1 else 0))
  have hE : 3≤E := hNom.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hU : E≤12 := max_le (max_le (hNom.2.trans (by decide)) ((hRole _ _).trans (by decide))) (hLow i z)
  have hS : (if s=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
  change 1≤E-(if s=2 then 1 else 0) ∧ E-(if s=2 then 1 else 0)≤12
  exact ⟨by omega,(Nat.sub_le _ _).trans hU⟩

theorem t31_nom_mono (upper : Bool) (n q : H31Near) (i : ℕ)
    (h : ∀ j, n j=true → q j=true) :
    t31Nom upper n i≤t31Nom upper q i := by
  unfold t31Nom
  split
  · exact le_rfl
  · split
    · rename_i hE
      have hQ : i=25 ∨ (List.finRange 5).any (fun j=>decide (h31NearRank j=i) && q j) := by
        rcases hE with h1 | hE
        · exact Or.inl h1
        · obtain ⟨j,hj,h1⟩ := List.any_eq_true.mp hE
          simp only [Bool.and_eq_true] at h1
          exact Or.inr (List.any_eq_true.mpr ⟨j,hj,by simp only [Bool.and_eq_true]; exact ⟨h1.1,h j h1.2⟩⟩)
      rw [if_pos hQ]
    · simp only [Nat.add_zero,Nat.le_add_right]

theorem t31_eff_mono (r : H31Case) (i x y : ℕ) (s : Fin 3) (z : Bool)
    (h : x≤y) : t31Eff r i x s z≤t31Eff r i y s z :=
    Nat.sub_le_sub_right (max_le_max_right _ (max_le_max_right _ h)) _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem t31_score_rows_mono :
    ∀ (p k : Fin 3) (x y : Fin 12) (g : Fin 3) (b : Bool), x ≤ y →
      t31Score (p.val+28) (k.val+16) (x.val+1) g.val b ≤
      t31Score (p.val+28) (k.val+16) (y.val+1) g.val b := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem t31_known_rows_mono :
    ∀ (p k : Fin 3) (d : Fin 12) (g h : Fin 3) (b : Bool), g ≤ h →
      t31Score (p.val+28) (k.val+16) (d.val+1) g.val b ≤
      t31Score (p.val+28) (k.val+16) (d.val+1) h.val b := by decide +kernel

theorem t31_known_clamp (p k d g : ℕ) (bad : Bool) :
    t31Score p k d (min g 2) bad=t31Score p k d g bad := by
  by_cases hg : 2≤g
  · simp [t31Score,hg]
  · rw [show min g 2=g by omega]

theorem t31_score_mono (p k x y g : ℕ) (b : Bool)
    (hp : 28≤p ∧ p≤30) (hk : 16≤k ∧ k≤18) (hx : 1≤x) (hy : y≤12) (hxy : x≤y) :
    t31Score p k x g b≤t31Score p k y g b := by
  have h := t31_score_rows_mono (⟨p-28,by omega⟩ : Fin 3) ⟨k-16,by omega⟩
    ⟨x-1,by omega⟩ ⟨y-1,by omega⟩ ⟨min g 2,by omega⟩ b (by change x-1≤y-1; omega)
  dsimp only at h
  rwa [show p-28+28=p by omega,show k-16+16=k by omega,show x-1+1=x by omega,
    show y-1+1=y by omega,t31_known_clamp,t31_known_clamp] at h

theorem t31_known_mono (p k d g h : ℕ) (b : Bool)
    (hp : 28≤p ∧ p≤30) (hk : 16≤k ∧ k≤18) (hd : 1≤d ∧ d≤12) (hgh : g≤h) :
    t31Score p k d g b≤t31Score p k d h b := by
  have he := t31_known_rows_mono (⟨p-28,by omega⟩ : Fin 3) ⟨k-16,by omega⟩ ⟨d-1,by omega⟩
    ⟨min g 2,by omega⟩ ⟨min h 2,by omega⟩ b (by change min g 2≤min h 2; exact min_le_min hgh le_rfl)
  dsimp only at he
  rwa [show p-28+28=p by omega,show k-16+16=k by omega,show d-1+1=d by omega,
    t31_known_clamp,t31_known_clamp] at he

private theorem t31_fold_min_mono {α : Type*} (l : List α) (f g : α → ℤ) (a b : ℤ)
    (h : ∀ i∈l,f i≤g i) (hab : a≤b) : (l.map f).foldl min a≤(l.map g).foldl min b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons i l ih =>
    exact ih _ _ (fun j hj=>h j (List.mem_cons_of_mem _ hj)) (min_le_min hab (h i (by simp)))

theorem t31_floor_mono (r : H31Case) (extra upper : Bool) (n q : H31Near) (i : Fin 30)
    (h : ∀ j, n j=true → q j=true) (hk : 16≤r.k ∧ r.k≤18) :
    t31Floor extra upper r n i.val≤t31Floor extra upper r q i.val := by
  unfold t31Floor
  apply t31_fold_min_mono
  · rintro ⟨u,z⟩ _
    have hp : 28≤t31P extra r ∧ t31P extra r≤30 := by
      unfold t31P t31H
      split <;> split <;> omega
    have hMon := t31_eff_mono r i.val _ _ u z (t31_nom_mono upper n q i.val h)
    apply sub_le_sub_right
    exact_mod_cast t31_score_mono (t31P extra r) r.k _ _ _ _ hp hk
      (t31_eff_bounds r upper n i u z).1 (t31_eff_bounds r upper q i u z).2 hMon
  · rfl

private theorem t31_list_sum_mono {α : Type*} (l : List α) (f g : α → ℤ) (h : ∀ i∈l,f i≤g i) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    exact add_le_add (h x (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem t31_floors_mono (r : H31Case) (extra upper : Bool) (n q : H31Near)
    (h : ∀ j, n j=true → q j=true) (hk : 16≤r.k ∧ r.k≤18) :
    t31FloorSum extra upper r n ≤ t31FloorSum extra upper r q := by
  unfold t31FloorSum
  apply t31_list_sum_mono
  intro i hi
  have hi' := List.mem_range.mp hi
  have hH : t31H extra≤30 := by cases extra <;> decide
  by_cases h0 : i=max35Rank r.a
  · simp only [if_pos h0,le_refl]
  · simpa only [if_neg h0] using t31_floor_mono r extra upper n q ⟨i,hi'.trans_le hH⟩ h hk

theorem t31_exact_for_actual (extra upper : Bool) (n : H31Near) (hu : extra=true → upper=true) :
    t31Valid extra upper (t31Pick extra upper (h31FrontIndex n)) n := by
  obtain ⟨hN,hAllowed⟩ := t31_front_index_good n
  obtain ⟨_,ha,hCenter,hk,hBad,hHalf,hScore⟩ := t31_exact_numeric extra upper (h31FrontIndex n) hu
  have hMono := t31_floors_mono _ extra upper (h31Front (h31FrontIndex n)) n hN hk
  exact ⟨hAllowed extra upper hu,ha,hCenter,hk,hBad,hHalf,
    hScore.trans_le (add_le_add (add_le_add (add_le_add hMono le_rfl) le_rfl) le_rfl)⟩

#print axioms t31_exact_for_actual
end Wowii384b.Marking

