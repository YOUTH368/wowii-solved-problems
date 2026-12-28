/- SPDX-License-Identifier: MIT -/
import SmallQuartet
import QuartetCore

namespace QuartetMulticycle
open Set OddEPG QuartetCore SmallQuartet

def qIndex (h j : ℤ) : Fin 2 := if j=2*h-2 then 0 else 1

def next (h j : ℤ) : ℤ :=
  if j+1=2*h-2 then 0 else if j+1=2*h then 2*h-2 else j+1

def vSlot (h : ℤ) (c : Fin 6) (j : ℤ) (t : Bool) : ℤ :=
  if j<2*h-2 then if t then coreMiddle h j else j
  else 2*h-1+qVertex c (qPos false (qIndex h j)+(if t then 1 else 0))

def dLen (h : ℤ) (c : Fin 6) (b : Bool) (j : ℤ) : ℤ :=
  if j<2*h-2 then coreLength h b j else qLength c (qPos b (qIndex h j))

theorem next_bounds (h j : ℤ) (hh : 4≤ h) (hj : 0≤ j) (hjk : j<2*h) :
    0≤ next h j ∧ next h j<2*h := by
  unfold next
  split <;> omega

theorem next_inj (h i j : ℤ) (_hh : 4≤ h) (_hi : 0≤ i) (_hij : i<2*h)
    (_hj : 0≤ j) (_hjk : j<2*h) (he : next h i=next h j) : i=j := by
  unfold next at he
  omega

theorem qIndex_inj (h i j : ℤ) (_hi : 2*h-2≤ i) (_hij : i<2*h)
    (_hj : 2*h-2≤ j) (_hjk : j<2*h) (he : qIndex h i=qIndex h j) : i=j := by
  unfold qIndex at he
  by_cases h1 : i=2*h-2 <;> by_cases h2 : j=2*h-2 <;> simp [h1,h2] at he <;> omega

theorem qPos_endpoint_inj : ∀ (i j : Fin 2) (b c : Bool),
    qPos false i+(if b then 1 else 0)=qPos false j+(if c then 1 else 0) → i=j ∧ b=c := by decide

theorem qPos_endpoint : ∀ i : Fin 2,
    qPos false i+1=qPos true i := by decide

theorem qPos_next (h j : ℤ) (_hj : 2*h-2≤ j) (_hjk : j<2*h) :
    qPos false (qIndex h (next h j))=qPos true (qIndex h j)+1 := by
  have hn0 : next h (2*h-2)=2*h-1 := by
    unfold next
    rw [if_neg (by omega),if_neg (by omega)]
    omega
  have hn1 : next h (2*h-1)=2*h-2 := by
    unfold next
    rw [if_neg (by omega),if_pos (by omega)]
  have hq0 : qIndex h (2*h-2)=0 := by simp [qIndex]
  have hq1 : qIndex h (2*h-1)=1 := by
    unfold qIndex
    rw [if_neg (by omega)]
  by_cases hlt : j=2*h-2
  · rw [hlt,hn0,hq0,hq1]
    decide
  · have he : j=2*h-1 := by omega
    rw [he,hn1,hq0,hq1]
    decide

theorem coreMiddle_low (h j : ℤ) (_hh : 4≤ h) (hj : 0≤ j) (_hjk : j<2*h-2) :
    2*h-2≤ coreMiddle h j := by
  by_cases hlt : j+1<2*h-2
  · have := coreMiddle_regular_bounds h j hj hlt
    omega
  · simp [coreMiddle,hlt]

theorem core_extreme (h j : ℤ) (hj : 0≤ j) (hjk : j<2*h-2) (t : Bool) :
    (if t then coreMiddle h j else j)≤2*h-2 ∨ 6*h-2≤(if t then coreMiddle h j else j) := by
  cases t
  · left; simp; omega
  · simp only [if_true]
    by_cases hlt : j+1<2*h-2
    · exact Or.inr (coreMiddle_regular_bounds h j hj hlt).1
    · exact Or.inl (by simp [coreMiddle,hlt])

theorem vSlot_bounds (h j : ℤ) (c : Fin 6) (t : Bool) (hh : 4≤ h) (hj : 0≤ j) (hjk : j<2*h) :
    0≤ vSlot h c j t ∧ vSlot h c j t<8*h+1 := by
  unfold vSlot
  by_cases hlt : j<2*h-2
  · rw [if_pos hlt]
    cases t
    · simp; omega
    · simp only [if_true]
      by_cases hlt' : j+1<2*h-2
      · have := coreMiddle_regular_bounds h j hj hlt'
        omega
      · simp [coreMiddle,hlt']; omega
  · rw [if_neg hlt]
    have := qVertex_bound c (qPos false (qIndex h j)+(if t then 1 else 0))
    omega

theorem vSlot_inj (h i j : ℤ) (c : Fin 6) (b d : Bool) (hh : 4≤ h)
    (hi : 0≤ i) (hik : i<2*h) (hj : 0≤ j) (hjk : j<2*h)
    (he : vSlot h c i b=vSlot h c j d) : i=j ∧ b=d := by
  by_cases h1 : i<2*h-2 <;> by_cases h2 : j<2*h-2
  · simp only [vSlot,if_pos h1,if_pos h2] at he
    cases b <;> cases d
    · simp at he ⊢; exact he
    · simp at he
      have := coreMiddle_low h j hh hj h2
      omega
    · simp at he
      have := coreMiddle_low h i hh hi h1
      omega
    · simp only [if_true] at he
      have hij : i=j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact coreMiddle_inj h i j hh hi hlt h2 he
        · exact coreMiddle_inj h j i hh hj hgt h1 he.symm
      exact ⟨hij,rfl⟩
  · simp only [vSlot,if_pos h1,if_neg h2] at he
    have hh' := core_extreme h i hi h1 b
    have hq := qVertex_bound c (qPos false (qIndex h j)+(if d then 1 else 0))
    omega
  · simp only [vSlot,if_neg h1,if_pos h2] at he
    have hh' := core_extreme h j hj h2 d
    have hq := qVertex_bound c (qPos false (qIndex h i)+(if b then 1 else 0))
    omega
  · simp only [vSlot,if_neg h1,if_neg h2] at he
    have heq : qVertex c (qPos false (qIndex h i)+(if b then 1 else 0))=
      qVertex c (qPos false (qIndex h j)+(if d then 1 else 0)) := by omega
    have he' := qVertex_inj c _ _ heq
    obtain ⟨hi',hb⟩ := qPos_endpoint_inj (qIndex h i) (qIndex h j) b d he'
    exact ⟨qIndex_inj h i j (by omega) hik (by omega) hjk hi',hb⟩

theorem dLen_bounds (h j : ℤ) (c : Fin 6) (b : Bool) (hh : 4≤ h) (hj : 0≤ j) (hjk : j<2*h) :
    dLen h c b j∈Icc 1 (4*h) := by
  unfold dLen
  by_cases hlt : j<2*h-2
  · rw [if_pos hlt]
    exact (coreLength_bounds h j hh hj hlt b).1
  · rw [if_neg hlt,mem_Icc]
    have := qLength_bound c (qPos b (qIndex h j))
    omega

theorem dLen_inj (h i j : ℤ) (c : Fin 6) (b d : Bool) (hh : 4≤ h)
    (hi : 0≤ i) (hik : i<2*h) (hj : 0≤ j) (hjk : j<2*h)
    (he : dLen h c b i=dLen h c d j) : b=d ∧ i=j := by
  by_cases h1 : i<2*h-2 <;> by_cases h2 : j<2*h-2
  · simp only [dLen,if_pos h1,if_pos h2] at he
    exact coreLength_inj h i j hh hi h1 hj h2 b d he
  · simp only [dLen,if_pos h1,if_neg h2] at he
    have hB := (coreLength_bounds h i hh hi h1 b).2
    have hQ := qLength_bound c (qPos d (qIndex h j))
    exact False.elim (hB (he.symm ▸ hQ))
  · simp only [dLen,if_neg h1,if_pos h2] at he
    have hB := (coreLength_bounds h j hh hj h2 d).2
    have hQ := qLength_bound c (qPos b (qIndex h i))
    exact False.elim (hB (he ▸ hQ))
  · simp only [dLen,if_neg h1,if_neg h2] at he
    obtain ⟨hb,hidx⟩ := qPos_inj b d (qIndex h i) (qIndex h j) (qLength_inj c _ _ he)
    exact ⟨hb,qIndex_inj h i j (by omega) hik (by omega) hjk hidx⟩

theorem dLen_surj (h a : ℤ) (c : Fin 6) (hh : 4≤ h) (ha : a∈Icc 1 (4*h)) :
    ∃ b j,0≤ j ∧ j<2*h ∧ dLen h c b j=a := by
  by_cases hq : a∈Icc 2 5
  · have hqa := mem_Icc.mp hq
    let a6 : Fin 6 := ⟨a.toNat,by omega⟩
    have ha6 : 2≤ a6.val := by dsimp [a6]; omega
    obtain ⟨p,hp⟩ := qLength_onto c a6 ha6
    obtain ⟨b,i,hi⟩ := qPos_onto p
    let j := 2*h-2+(i.val:ℤ)
    have hj : 2*h-2≤ j ∧ j<2*h := by dsimp [j]; have := i.isLt; omega
    have hidx : qIndex h j=i := by
      fin_cases i <;> simp [qIndex,j]
    refine ⟨b,j,by omega,hj.2,?_⟩
    unfold dLen
    rw [if_neg (by omega),hidx,hi,hp]
    dsimp [a6]
    omega
  · obtain ⟨b,j,hj,hjk,he⟩ := coreLength_surj h a hh ha hq
    exact ⟨b,j,hj,by omega,by simp [dLen,hjk,he]⟩

theorem qCyclic (h : ℤ) (c : Fin 6) (i : Fin 4) (hh : 4≤ h) :
    cyclicDist (2*h) (2*h-1+qVertex c i) (2*h-1+qVertex c (i+1))=qLength c i := by
  unfold cyclicDist
  rw [show 2*h-1+qVertex c (i+1)-(2*h-1+qVertex c i)=qVertex c (i+1)-qVertex c i by ring]
  rw [qLength_abs]
  have hq := qLength_bound c i
  rw [min_eq_left (by omega)]

theorem vLeft (h j : ℤ) (c : Fin 6) (hh : 4≤ h) (hj : 0≤ j) (_hjk : j<2*h) :
    cyclicDist (2*h) (vSlot h c j false) (vSlot h c j true)=dLen h c false j := by
  by_cases hlt : j<2*h-2
  · simp only [vSlot,dLen,if_pos hlt,Bool.false_eq_true,if_false,if_true]
    exact coreLeft h j hh hj hlt
  · simp only [vSlot,dLen,if_neg hlt,Bool.false_eq_true,if_false,if_true,add_zero]
    exact qCyclic h c _ hh

theorem vRight (h j : ℤ) (c : Fin 6) (hh : 4≤ h) (hj : 0≤ j) (hjk : j<2*h) :
    cyclicDist (2*h) (vSlot h c j true) (vSlot h c (next h j) false)=dLen h c true j := by
  by_cases hlt : j<2*h-2
  · have hN : next h j=coreNext h j := by unfold next coreNext; split <;> omega
    have hNlt : next h j<2*h-2 := by unfold next; split <;> omega
    have hNlt' : coreNext h j<2*h-2 := hN ▸ hNlt
    simp only [vSlot,dLen,if_pos hlt,if_true,Bool.false_eq_true,if_false,hN,if_pos hNlt']
    exact coreRight h j hh hj hlt
  · have hNlt : ¬next h j<2*h-2 := by unfold next; split <;> omega
    simp only [vSlot,dLen,if_neg hlt,if_neg hNlt,if_true,Bool.false_eq_true,if_false,add_zero]
    rw [qPos_endpoint,qPos_next h j (by omega) hjk]
    exact qCyclic h c _ hh

#print axioms next_bounds
#print axioms next_inj
#print axioms qPos_next
#print axioms vSlot_bounds
#print axioms vSlot_inj
#print axioms dLen_bounds
#print axioms dLen_inj
#print axioms dLen_surj
#print axioms vLeft
#print axioms vRight
end QuartetMulticycle
