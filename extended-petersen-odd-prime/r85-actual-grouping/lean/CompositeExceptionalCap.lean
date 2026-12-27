import CompositeSupportBridge
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace CompositeExceptionalCap
open Function Finset CompositeSupportBridge CompositeFoldedCounts

def heavyOrDiv (p a : ℕ) : Prop := multi a ∨ a % p = 0
instance (p : ℕ) : DecidablePred (heavyOrDiv p) := fun a => inferInstanceAs (Decidable (multi a ∨ a % p = 0))

theorem heavyOrDiv_periodic (p : ℕ) (hp : p ∣ 5005) : Periodic (heavyOrDiv p) 5005 := by
  intro a
  have hm : 5005 % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hp
  simp only [heavyOrDiv,multi_periodic a,Nat.add_mod a 5005,hm,add_zero,Nat.mod_mod]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap5_full : Nat.count (fun a => heavyOrDiv 5 (a+1)) 5005 = 1117 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap5_half : Nat.count (fun a => heavyOrDiv 5 (a+1)) 2502 = 558 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap7_full : Nat.count (fun a => heavyOrDiv 7 (a+1)) 5005 = 877 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap7_half : Nat.count (fun a => heavyOrDiv 7 (a+1)) 2502 = 438 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap11_full : Nat.count (fun a => heavyOrDiv 11 (a+1)) 5005 = 685 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap11_half : Nat.count (fun a => heavyOrDiv 11 (a+1)) 2502 = 342 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap13_full : Nat.count (fun a => heavyOrDiv 13 (a+1)) 5005 = 637 := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem cap13_half : Nat.count (fun a => heavyOrDiv 13 (a+1)) 2502 = 318 := by decide

/-- Upper bound on exact full-folded multi or fixed-divisor support count.
The bound is sharp for p=5; smaller p-support classes have fewer elements. -/
theorem folded_cap (q p : ℕ) (hp : p ∈ P4) :
    2*foldedCount (heavyOrDiv p) (5005*(2*q+1)) ≤ 1117*(2*q+1)-1 := by
  have hpd : p ∣ 5005 := by
    simp only [P4,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  rw [folded_period_formula (heavyOrDiv p) (heavyOrDiv_periodic p hpd)]
  simp only [P4,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · rw [cap5_full,cap5_half]; omega
  · rw [cap7_full,cap7_half]; omega
  · rw [cap11_full,cap11_half]; omega
  · rw [cap13_full,cap13_half]; omega

/-- For actual X, count singleton support p and count multi-support
together. Their disjoint union is contained in the full cap predicate. -/
theorem exceptional_singleton_cap (q k eps : ℕ) (X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1) (he : eps≤1)
    (hk : X.card=k) (hX : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2))
    (p : ℕ) :
    2*((X.filter (fun a => support P4 a={p})).card +
      (X.filter (fun a => 2 ≤ (support P4 a).card)).card) ≤ X.card-eps := by
  let L := X.filter (fun a => support P4 a={p})
  let M := X.filter (fun a => 2 ≤ (support P4 a).card)
  let W := Icc 1 ((5005*(2*q+1)-1)/2)
  have hd : Disjoint L M := by
    apply disjoint_left.mpr
    intro a ha hb
    have hL := (mem_filter.mp ha).2
    have hM := (mem_filter.mp hb).2
    rw [hL,card_singleton] at hM
    omega
  by_cases hp : p ∈ P4
  · have hsub : L∪M ⊆ W.filter (heavyOrDiv p) := by
      intro a ha
      rcases mem_union.mp ha with hl|hm
      · obtain ⟨haX,has⟩ := mem_filter.mp hl
        have hpa : p ∈ support P4 a := by rw [has]; simp
        have hpd := Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp hpa).2
        exact mem_filter.mpr ⟨hX haX,Or.inr hpd⟩
      · obtain ⟨haX,has⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hX haX,Or.inl ((multi_iff_support a).mpr has)⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd] at hc
    have hfc := folded_cap q p hp
    rw [foldedCount_eq_card] at hfc
    change 2*(W.filter (heavyOrDiv p)).card ≤ 1117*(2*q+1)-1 at hfc
    change 2*(L.card+M.card)≤X.card-eps
    have hh : 1117*(2*q+1)≤k := by linarith only [hn,Nat.zero_le q]
    rw [hk]
    exact le_trans (Nat.mul_le_mul_left 2 hc)
      (le_trans hfc (le_trans (Nat.sub_le_sub_right hh 1) (Nat.sub_le_sub_left he k)))
  · have hL : L=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have has := (mem_filter.mp ha).2
      have hpa : p ∈ support P4 a := by rw [has]; simp
      exact hp (mem_filter.mp hpa).1
    have hsub : M ⊆ W.filter multi := by
      intro a ha
      obtain ⟨haX,has⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hX haX,(multi_iff_support a).mpr has⟩
    have hc := card_le_card hsub
    have hfc := (exceptional_counts q).2.1
    rw [foldedCount_eq_card] at hfc
    change 2*(W.filter multi).card=397*(2*q+1)-1 at hfc
    change 2*(L.card+M.card)≤X.card-eps
    rw [hL,card_empty,zero_add]
    have hh : 397*(2*q+1)≤k := by linarith only [hn,Nat.zero_le q]
    rw [hk]
    exact le_trans (Nat.mul_le_mul_left 2 hc)
      (le_trans (le_of_eq hfc) (le_trans (Nat.sub_le_sub_right hh 1) (Nat.sub_le_sub_left he k)))

#print axioms heavyOrDiv_periodic
#print axioms cap5_full
#print axioms cap5_half
#print axioms cap7_full
#print axioms cap7_half
#print axioms cap11_full
#print axioms cap11_half
#print axioms cap13_full
#print axioms cap13_half
#print axioms folded_cap
#print axioms exceptional_singleton_cap

end CompositeExceptionalCap
