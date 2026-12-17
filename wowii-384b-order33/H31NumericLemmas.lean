import H31Numeric

namespace Wowii384b.Marking
open Finset

def h31FrontIndex (n : H31Near) : Fin 6 :=
  match ((List.finRange 5).filter (fun i=> !n i)).getLast? with
  | none => 0
  | some i => ⟨i.val+1,by have := i.isLt; omega⟩

theorem h31_front_index_good : ∀ (n : H31Near),
    (∀ i, h31Front (h31FrontIndex n) i=true → n i=true) ∧
    ∀ (m : Fin 4) (pair : Bool),
      max35Allowed (max35Mask m) (h31NearMask n) (h31Pick (h31FrontIndex n) m pair).a ∧
      max35Allowed (max35Mask m) (h31NearMask n) (h31Pick (h31FrontIndex n) m pair).b := by
  decide +kernel

theorem h31_nom_bounds : ∀ (m : Fin 4) (n : H31Near) (i : Fin 31),
    3≤h31Nom (max35Mask m) n i.val ∧ h31Nom (max35Mask m) n i.val≤11 := by
  decide +kernel

theorem h31_eff_bounds (r : H31Case) (m : Fin 4) (n : H31Near) (i : Fin 31)
    (a b : Fin 3) (x : Fin 3) (y z : Bool) (hxy : x=0 ∨ y=false) :
    1≤h31Eff r i.val (h31Nom (max35Mask m) n i.val) a b x y z ∧
      h31Eff r i.val (h31Nom (max35Mask m) n i.val) a b x y z≤12 := by
  have hNom := h31_nom_bounds m n i
  have hRole : ∀ (a : Fin 8) (s : Fin 3), max35RoleDeg a s≤11 := by decide +kernel
  have hLow : ∀ (i : Fin 31) (x : Fin 3) (y z : Bool), x=0 ∨ y=false →
      h31LowDegree (i.val+2) (h31X x y) (if z then 1 else 0)≤12 := by decide +kernel
  let E := max (max (h31Nom (max35Mask m) n i.val) (max (max35RoleDeg r.a a) (max35RoleDeg r.b b)))
    (h31LowDegree (i.val+2) (h31X x y) (if z then 1 else 0))
  have hE : 3≤E := hNom.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hU : E≤12 := max_le
    (max_le (hNom.2.trans (by decide)) (max_le ((hRole _ _).trans (by decide)) ((hRole _ _).trans (by decide))))
    (hLow i x y z hxy)
  have hA : (if a=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
  have hB : (if b=2 then 1 else 0 : ℕ)≤1 := by split <;> decide
  change 1≤E-((if a=2 then 1 else 0)+(if b=2 then 1 else 0)) ∧
    E-((if a=2 then 1 else 0)+(if b=2 then 1 else 0))≤12
  exact ⟨by omega,(Nat.sub_le _ _).trans hU⟩

theorem h31_nom_mono (m : Caps39) (n q : H31Near) (i : ℕ)
    (h : ∀ j, n j=true → q j=true) : h31Nom m n i≤h31Nom m q i := by
  unfold h31Nom
  split
  · rename_i hE
    have hQ : i=25 ∨ i=30 ∨ (List.finRange 5).any (fun j=>decide (h31NearRank j=i) && q j) := by
      rcases hE with h1 | h2 | hE
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨j,hj,h1⟩ := List.any_eq_true.mp hE
        simp only [Bool.and_eq_true] at h1
        exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨j,hj,by simp only [Bool.and_eq_true]; exact ⟨h1.1,h j h1.2⟩⟩))
    rw [if_pos hQ]
  · simp only [Nat.add_zero,Nat.le_add_right]

theorem h31_eff_mono (r : H31Case) (i x y : ℕ) (a b : Fin 3) (A : Fin 3) (B Z : Bool)
    (h : x≤y) : h31Eff r i x a b A B Z≤h31Eff r i y a b A B Z :=
    Nat.sub_le_sub_right (max_le_max_right _ (max_le_max_right _ h)) _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem h31_score_rows_mono :
    ∀ (p k : Fin 3) (x y : Fin 12) (g : Fin 3) (b : Bool), x ≤ y →
      h31Score (p.val+29) (k.val+17) (x.val+1) g.val b ≤
      h31Score (p.val+29) (k.val+17) (y.val+1) g.val b := by
  decide +kernel

theorem h31_score_mono (p k x y g : ℕ) (b : Bool)
    (hp : 29≤p ∧ p≤31) (hk : 17≤k ∧ k≤19) (hx : 1≤x) (hy : y≤12) (hxy : x≤y) :
    h31Score p k x g b≤h31Score p k y g b := by
  have h := h31_score_rows_mono (⟨p-29,by omega⟩ : Fin 3) ⟨k-17,by omega⟩
    ⟨x-1,by omega⟩ ⟨y-1,by omega⟩ ⟨min g 2,by omega⟩ b (by change x-1≤y-1; omega)
  dsimp only at h
  rw [show p-29+29=p by omega,show k-17+17=k by omega,show x-1+1=x by omega,show y-1+1=y by omega] at h
  by_cases hg : 2≤g
  · rw [show min g 2=2 by omega] at h
    simp only [h31Score,if_pos hg]
    exact h
  · rwa [show min g 2=g by omega] at h

private theorem h31_fold_min_mono {α : Type*} (l : List α) (f g : α → ℤ) (a b : ℤ)
    (h : ∀ i∈l,f i≤g i) (hab : a≤b) : (l.map f).foldl min a≤(l.map g).foldl min b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons i l ih =>
    exact ih _ _ (fun j hj=>h j (List.mem_cons_of_mem _ hj)) (min_le_min hab (h i (by simp)))

theorem h31_floor_mono (r : H31Case) (m : Fin 4) (n q : H31Near) (pair : Bool) (i : Fin 31)
    (h : ∀ j, n j=true → q j=true) (hk : 17≤r.k ∧ r.k≤19) :
    h31Floor r (max35Mask m) n pair i.val≤h31Floor r (max35Mask m) q pair i.val := by
  unfold h31Floor
  apply h31_fold_min_mono
  · rintro ⟨u,v,x,y,z⟩ hm
    have hh := (List.mem_filter.mp hm).2
    have hxy : x=0 ∨ y=false := by
      by_cases hp : pair = true
      · left
        change (h31Status r.a i.val u && h31Status r.b i.val v && (if pair then decide (x=0) else !y))=true at hh
        simp only [hp,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
        exact hh.2
      · right
        change (h31Status r.a i.val u && h31Status r.b i.val v && (if pair then decide (x=0) else !y))=true at hh
        simp only [hp,Bool.and_eq_true] at hh
        cases y <;> simp_all
    have hp : 29≤h31P r ∧ h31P r≤31 := by
      unfold h31P
      split <;> split <;> omega
    have hMon := h31_eff_mono r i.val _ _ u v x y z (h31_nom_mono (max35Mask m) n q i.val h)
    apply sub_le_sub_right
    exact_mod_cast h31_score_mono (h31P r) r.k _ _ _ _ hp hk
      (h31_eff_bounds r m n i u v x y z hxy).1 (h31_eff_bounds r m q i u v x y z hxy).2 hMon
  · rfl

private theorem h31_list_sum_mono {α : Type*} (l : List α) (f g : α → ℤ) (h : ∀ i∈l,f i≤g i) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    exact add_le_add (h x (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem h31_floors_mono (r : H31Case) (m : Fin 4) (n q : H31Near) (pair : Bool)
    (h : ∀ j, n j=true → q j=true) (hk : 17≤r.k ∧ r.k≤19) :
    h31FloorSum r (max35Mask m) n pair ≤ h31FloorSum r (max35Mask m) q pair := by
  unfold h31FloorSum
  apply h31_list_sum_mono
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases h0 : i=max35Rank r.a ∨ i=max35Rank r.b
  · simp only [if_pos h0,le_refl]
  · simpa only [if_neg h0] using h31_floor_mono r m n q pair ⟨i,hi'⟩ h hk

theorem h31_exact_for_actual (m : Fin 4) (n : H31Near) (pair : Bool) :
    h31Valid (h31Pick (h31FrontIndex n) m pair) (max35Mask m) n pair := by
  obtain ⟨hN,hAllowed⟩ := h31_front_index_good n
  obtain ⟨_,_,hC,ha,hb,hk,hBa,hBb,hScore⟩ := h31_exact_numeric (h31FrontIndex n) m pair
  have hMono := h31_floors_mono _ m (h31Front (h31FrontIndex n)) n pair hN hk
  exact ⟨(hAllowed m pair).1,(hAllowed m pair).2,hC,ha,hb,hk,hBa,hBb,
    hScore.trans_le (add_le_add (add_le_add (add_le_add (add_le_add hMono le_rfl) le_rfl) le_rfl) le_rfl)⟩

#print axioms h31_exact_for_actual
end Wowii384b.Marking

