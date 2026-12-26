/- SPDX-License-Identifier: MIT -/
import EvenEPGLabels
import OddEPGStepArithmetic
set_option warningAsError true
namespace EvenEPG

def evenIndex (h j : ℤ) : ℤ :=
  if j < h then pairIndex h j else if j=2*h-1 then h else pairIndex h j-1

def oddLen (h j : ℤ) : ℤ := 2*pairIndex h j-1
def evenLen (h j : ℤ) : ℤ := 2*evenIndex h j

def slotInt (h : ℤ) (sw : ℤ → Bool) (b : Bool) (j : ℤ) : ℤ :=
  if b = sw (pairIndex h j) then oddLen h j else evenLen h j

def signedOdd (h j : ℤ) : ℤ := if j < h then -oddLen h j else oddLen h j
def signedEven (h j : ℤ) : ℤ := if j < h then evenLen h j else -evenLen h j

def signedStep (h : ℤ) (sw : ℤ → Bool) (b : Bool) (j : ℤ) : ℤ :=
  if b = sw (pairIndex h j) then signedOdd h j else signedEven h j

def nextRank (h j : ℤ) : ℤ := if j=2*h-1 then 0 else j+1

theorem evenIndex_bounds {h j : ℤ} (_hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    1 ≤ evenIndex h j ∧ evenIndex h j ≤ 2*h := by
  unfold evenIndex pairIndex
  split
  · omega
  · split <;> omega

theorem evenIndex_inj {h j l : ℤ} (_hh : 1 ≤ h)
    (hj : 0 ≤ j) (_hju : j < 2*h) (hl : 0 ≤ l) (_hlu : l < 2*h)
    (he : evenIndex h j = evenIndex h l) : j=l := by
  unfold evenIndex pairIndex at he
  by_cases h1 : j < h <;> by_cases h2 : l < h
  · simp only [if_pos h1,if_pos h2] at he
    omega
  · simp only [if_pos h1,if_neg h2] at he
    split at he <;> omega
  · simp only [if_neg h1,if_pos h2] at he
    split at he <;> omega
  · simp only [if_neg h1,if_neg h2] at he
    split at he <;> split at he <;> omega

theorem evenIndex_surj {h i : ℤ} (_hh : 1 ≤ h) (hi : 1 ≤ i) (hu : i ≤ 2*h) :
    ∃ j, 0 ≤ j ∧ j < 2*h ∧ evenIndex h j = i := by
  by_cases h1 : h < i
  · refine ⟨i-h-1,by omega,by omega,?_⟩
    unfold evenIndex pairIndex
    simp only [if_pos (show i-h-1 < h by omega)]
    omega
  · by_cases h2 : i=h
    · refine ⟨2*h-1,by omega,by omega,?_⟩
      rw [evenIndex,if_neg (show ¬ 2*h-1 < h by omega),if_pos rfl]
      omega
    · refine ⟨2*h-i-1,by omega,by omega,?_⟩
      unfold evenIndex pairIndex
      simp only [if_neg (show ¬ 2*h-i-1 < h by omega),if_neg (show 2*h-i-1≠2*h-1 by omega)]
      omega

theorem lengths_bounds {h j : ℤ} (hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    1 ≤ oddLen h j ∧ oddLen h j ≤ 4*h ∧ 1 ≤ evenLen h j ∧ evenLen h j ≤ 4*h := by
  have h1 := pairIndex_bounds hh hj hu
  have h2 := evenIndex_bounds hh hj hu
  unfold oddLen evenLen
  omega

theorem slotInt_bounds {h j : ℤ} (sw : ℤ → Bool) (b : Bool)
    (hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    1 ≤ slotInt h sw b j ∧ slotInt h sw b j ≤ 4*h := by
  have ht := lengths_bounds hh hj hu
  unfold slotInt
  split <;> omega

/-- All unsigned slot lengths are globally distinct across both layers. -/
theorem slotInt_inj {h j l : ℤ} (sw : ℤ → Bool) (b c : Bool)
    (hh : 1 ≤ h) (hj : 0 ≤ j) (hju : j < 2*h) (hl : 0 ≤ l) (hlu : l < 2*h)
    (he : slotInt h sw b j = slotInt h sw c l) : b=c ∧ j=l := by
  unfold slotInt at he
  by_cases h1 : b = sw (pairIndex h j) <;> by_cases h2 : c = sw (pairIndex h l)
  · rw [if_pos h1,if_pos h2] at he
    have hp : pairIndex h j = pairIndex h l := by unfold oddLen at he; omega
    have hEq := pairIndex_inj hj hju hl hlu hp
    subst l
    exact ⟨h1.trans h2.symm,rfl⟩
  · rw [if_pos h1,if_neg h2] at he
    unfold oddLen evenLen at he
    omega
  · rw [if_neg h1,if_pos h2] at he
    unfold oddLen evenLen at he
    omega
  · rw [if_neg h1,if_neg h2] at he
    have hp : evenIndex h j = evenIndex h l := by unfold evenLen at he; omega
    have hEq := evenIndex_inj hh hj hju hl hlu hp
    subst l
    exact ⟨by cases b <;> cases c <;> simp_all,rfl⟩

/-- All lengths 1,...,4h are used. -/
theorem slotInt_surj {h i : ℤ} (sw : ℤ → Bool) (hh : 1 ≤ h) (hi : 1 ≤ i) (hu : i ≤ 4*h) :
    ∃ b j, 0 ≤ j ∧ j < 2*h ∧ slotInt h sw b j = i := by
  by_cases h0 : i%2=0
  · obtain ⟨j,hj,hju,he⟩ := evenIndex_surj (h:=h) (i:=i/2) hh (by omega) (by omega)
    refine ⟨!sw (pairIndex h j),j,hj,hju,?_⟩
    unfold slotInt
    have hne : (!sw (pairIndex h j)) ≠ sw (pairIndex h j) := by cases sw (pairIndex h j) <;> decide
    rw [if_neg hne,evenLen,he]
    omega
  · obtain ⟨j,hj,hju,he⟩ := pairIndex_surj (h:=h) (i:=(i+1)/2) hh (by omega) (by omega)
    refine ⟨sw (pairIndex h j),j,hj,hju,?_⟩
    rw [slotInt,if_pos rfl,oddLen,he]
    omega

theorem abs_signedStep {h j : ℤ} (sw : ℤ → Bool) (b : Bool)
    (hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    |signedStep h sw b j| = slotInt h sw b j := by
  have ht := lengths_bounds hh hj hu
  unfold signedStep slotInt signedOdd signedEven
  by_cases he : b=sw (pairIndex h j)
  · rw [if_pos he,if_pos he]
    split <;> simp only [abs_neg,abs_of_nonneg (show 0 ≤ oddLen h j by omega)]
  · rw [if_neg he,if_neg he]
    split <;> simp only [abs_neg,abs_of_nonneg (show 0 ≤ evenLen h j by omega)]

theorem label_even (h : ℤ) (sw : ℤ → Bool) (j : ℤ) :
    label h sw (2*j)=j := by
  rw [label,if_pos (by omega)]
  omega

theorem label_odd (h : ℤ) (sw : ℤ → Bool) (j : ℤ) :
    label h sw (2*j+1)=middle h sw j := by
  rw [label,if_neg (by omega),show (2*j+1)/2=j by omega]

/-- Actual signed steps of the complete closed walk, including final return to 0. -/
theorem signed_pair_steps {h j : ℤ} {sw : ℤ → Bool} (hh : 1 ≤ h)
    (ha : admissible h sw) (hj : 0 ≤ j) (hu : j < 2*h) :
    OddEPG.StepRep (8*h+1) (label h sw (2*j)) (label h sw (2*j+1))
      (signedStep h sw false j) ∧
    OddEPG.StepRep (8*h+1) (label h sw (2*j+1)) (label h sw (2*nextRank h j))
      (signedStep h sw true j) := by
  rw [label_even,label_odd,label_even]
  unfold OddEPG.StepRep signedStep signedOdd signedEven oddLen evenLen evenIndex nextRank middle
  by_cases h1 : j < h
  · have hs : j ≠ 2*h-1 := by omega
    cases hs' : sw (pairIndex h j) <;> simp_all [pairIndex] <;> omega
  · by_cases h2 : j=2*h-1
    · have hi : pairIndex h j=1 := by rw [pairIndex,if_neg h1]; omega
      have hs' : sw (pairIndex h j)=false := by rw [hi]; exact swapped_closing_false hh ha
      simp_all; omega
    · cases hs' : sw (pairIndex h j) <;> simp_all [pairIndex] <;> omega

theorem nextRank_bounds {h j : ℤ} (_hh : 1 ≤ h) (hj : 0 ≤ j) (hu : j < 2*h) :
    0 ≤ nextRank h j ∧ nextRank h j < 2*h := by
  unfold nextRank
  split <;> omega

#print axioms evenIndex_bounds
#print axioms evenIndex_inj
#print axioms evenIndex_surj
#print axioms lengths_bounds
#print axioms slotInt_bounds
#print axioms slotInt_inj
#print axioms slotInt_surj
#print axioms abs_signedStep
#print axioms signed_pair_steps
#print axioms nextRank_bounds
end EvenEPG
