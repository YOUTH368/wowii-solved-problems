/- SPDX-License-Identifier: MIT -/
import CompositeCycleExpansion

namespace CompositeFixedIntervals

/-- Origin class for the two colors in the switched one-row base. -/
def J (b : Bool) (m j : ℕ) : Prop :=
  j < m ∧ if b then 2 ≤ j else j ≤ 1

/-- Clockwise interval from an origin to the next same-color origin,
excluding the latter. The two exceptional intervals are explicit. -/
def cols (b : Bool) (m j : ℕ) : List ℕ :=
  if b then
    if 2 ≤ j ∧ j+1 < m then [j] else if 2 ≤ j ∧ j+1=m then [j,0,1] else []
  else
    if j=0 then [0] else if j=1 then (List.range (m-1)).map (·+1) else []

theorem cols_mem_false (m j c : ℕ) (hm : 3 ≤ m) :
    c∈cols false m j ↔ (j=0 ∧ c=0) ∨ (j=1 ∧ 1 ≤ c ∧ c < m) := by
  unfold cols
  simp only [Bool.false_eq_true,if_false]
  by_cases h0 : j=0
  · simp [h0]
  · by_cases h1 : j=1
    · simp [h1]
      constructor
      · rintro ⟨t,ht,rfl⟩
        omega
      · intro ⟨hc,hcm⟩
        exact ⟨c-1,by omega,by omega⟩
    · simp [h0,h1]

theorem cols_mem_true (m j c : ℕ) :
    c∈cols true m j ↔ (2 ≤ j ∧ j+1 < m ∧ c=j) ∨
      (2 ≤ j ∧ j+1=m ∧ (c=j ∨ c=0 ∨ c=1)) := by
  unfold cols
  simp only [if_true]
  by_cases h1 : 2 ≤ j ∧ j+1 < m
  · rw [if_pos h1]
    simp only [List.mem_singleton]
    omega
  · by_cases h2 : 2 ≤ j ∧ j+1=m
    · rw [if_neg h1,if_pos h2]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · rw [if_neg h1,if_neg h2]
      simp only [List.not_mem_nil,false_iff]
      omega

theorem cols_nodup (b : Bool) (m j : ℕ) : (cols b m j).Nodup := by
  cases b
  · unfold cols
    simp only [Bool.false_eq_true,if_false]
    split
    · simp
    · split
      · exact List.Nodup.map (show Function.Injective (fun x : ℕ => x+1) from by intro x y h; dsimp at h; omega) List.nodup_range
      · simp
  · unfold cols
    simp only [if_true]
    split
    · simp
    · split
      · have h0 : j≠0 := by omega
        have h1 : j≠1 := by omega
        simp [h0,h1]
      · simp

theorem cols_origin_mem (b : Bool) (m j c : ℕ) (hm : 3 ≤ m)
    (hc : c∈cols b m j) : J b m j ∧ c < m := by
  cases b
  · rw [cols_mem_false m j c hm] at hc
    unfold J
    simp only [Bool.false_eq_true,if_false]
    omega
  · rw [cols_mem_true] at hc
    unfold J
    simp only [if_true]
    omega

theorem cols_disjoint (b : Bool) (m j j' : ℕ) (hm : 3 ≤ m) (hne : j≠j') :
    List.Disjoint (cols b m j) (cols b m j') := by
  intro c h1 h2
  cases b
  · rw [cols_mem_false m j c hm] at h1
    rw [cols_mem_false m j' c hm] at h2
    omega
  · rw [cols_mem_true] at h1 h2
    omega

theorem cols_cover (b : Bool) (m c : ℕ) (hm : 3 ≤ m) (hc : c < m) :
    ∃ j,J b m j ∧ c∈cols b m j := by
  cases b
  · by_cases h0 : c=0
    · exact ⟨0,by simp [J]; omega,(cols_mem_false m _ _ hm).mpr (Or.inl ⟨rfl,h0⟩)⟩
    · exact ⟨1,by simp [J]; omega,(cols_mem_false m _ _ hm).mpr (Or.inr ⟨rfl,by omega, hc⟩)⟩
  · by_cases h0 : c < 2
    · refine ⟨m-1,?_,(cols_mem_true _ _ _).mpr (Or.inr ⟨by omega,by omega,?_⟩)⟩
      · simp [J]; omega
      · omega
    · by_cases he : c+1=m
      · exact ⟨c,by simp [J]; omega,(cols_mem_true _ _ _).mpr (Or.inr ⟨by omega,he,Or.inl rfl⟩)⟩
      · exact ⟨c,by simp [J]; omega,(cols_mem_true _ _ _).mpr (Or.inl ⟨by omega,by omega,rfl⟩)⟩

/-- Each row is traversed in opposite direction to its neighbors. -/
def rowPath (l : List ℕ) (r : ℕ) : List (ℕ×ℕ) :=
  (if r%2=0 then l else l.reverse).map (fun c => (r,c))

def snake (R : ℕ) (l : List ℕ) : List (ℕ×ℕ) := (List.range R).flatMap (rowPath l)

theorem rowPath_mem (l : List ℕ) (r s c : ℕ) :
    (s,c)∈rowPath l r ↔ r=s ∧ c∈l := by
  unfold rowPath
  split <;> simp [Prod.mk.injEq,and_comm]

theorem snake_mem (R : ℕ) (l : List ℕ) (r c : ℕ) :
    (r,c)∈snake R l ↔ r < R ∧ c∈l := by
  simp [snake,List.mem_flatMap,rowPath_mem]

theorem snake_nodup (R : ℕ) (l : List ℕ) (hl : l.Nodup) : (snake R l).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro r _
    unfold rowPath
    split
    · exact hl.map (by intro a b h; exact (Prod.mk.inj h).2)
    · exact List.Nodup.map (show Function.Injective (fun c : ℕ => (r,c)) from by intro a b h; exact (Prod.mk.inj h).2) (List.nodup_reverse.mpr hl)
  · exact List.nodup_range.imp (fun h x hx hy => h
      (((rowPath_mem l _ x.1 x.2).mp hx).1.trans ((rowPath_mem l _ x.1 x.2).mp hy).1.symm))

theorem snakes_disjoint (b : Bool) (m R j j' : ℕ) (hm : 3 ≤ m) (hne : j≠j') :
    List.Disjoint (snake R (cols b m j)) (snake R (cols b m j')) := by
  rintro ⟨r,c⟩ h1 h2
  exact cols_disjoint b m j j' hm hne ((snake_mem R _ r c).mp h1).2 ((snake_mem R _ r c).mp h2).2

theorem snakes_cover (b : Bool) (m R r c : ℕ) (hm : 3 ≤ m) (hr : r < R) (hc : c < m) :
    ∃ j,J b m j ∧ (r,c)∈snake R (cols b m j) := by
  obtain ⟨j,hj,hc⟩ := cols_cover b m c hm hc
  exact ⟨j,hj,(snake_mem R _ r c).mpr ⟨hr,hc⟩⟩

#print axioms cols_mem_false
#print axioms cols_mem_true
#print axioms cols_nodup
#print axioms cols_origin_mem
#print axioms cols_disjoint
#print axioms cols_cover
#print axioms rowPath_mem
#print axioms snake_mem
#print axioms snake_nodup
#print axioms snakes_disjoint
#print axioms snakes_cover
end CompositeFixedIntervals
