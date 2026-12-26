/- SPDX-License-Identifier: MIT -/
import ActualOneSumOrder
set_option warningAsError true
set_option maxHeartbeats 0
namespace ParityBlock
open Finset

/-- Any natural-indexed bit word describes its first n cyclic edges.
The signed increments sum to zero, yielding a cyclic potential. -/
def cycleIndicator (b : ℕ → Bool) (i : ℕ) : ℤ := if b i then 1 else 0

def cycleMass (n : ℕ) (b : ℕ → Bool) : ℤ :=
  ∑ i ∈ range n, cycleIndicator b i

def cycleStep (n : ℕ) (b : ℕ → Bool) (i : ℕ) : ℤ :=
  (n : ℤ) * cycleIndicator b i - cycleMass n b

def cyclePotential (n : ℕ) (b : ℕ → Bool) (i : ℕ) : ℤ :=
  ∑ j ∈ range i, cycleStep n b j

def actualCycleRank (n : ℕ) (b : ℕ → Bool) (i : ℕ) : ℤ :=
  ((n : ℤ)+1) * cyclePotential n b i + i

def cycleNext (n i : ℕ) : ℕ := if i+1<n then i+1 else 0
def cyclePrev (n i : ℕ) : ℕ := if i=0 then n-1 else i-1

theorem cycleIndicator_bounds (b : ℕ → Bool) (i : ℕ) :
    0 ≤ cycleIndicator b i ∧ cycleIndicator b i ≤ 1 := by
  cases h : b i <;> simp [cycleIndicator,h]

theorem cycleMass_bounds (n : ℕ) (b : ℕ → Bool) :
    0 ≤ cycleMass n b ∧ cycleMass n b ≤ n := by
  unfold cycleMass
  refine ⟨sum_nonneg (fun i _ => (cycleIndicator_bounds b i).1),?_⟩
  calc
    _ ≤ ∑ _ ∈ range n, (1 : ℤ) := sum_le_sum (fun i _ => (cycleIndicator_bounds b i).2)
    _ = n := by simp

theorem cycleMass_pos_lt {n : ℕ} {b : ℕ → Bool}
    (h1 : ∃ i<n, b i = true) (h0 : ∃ i<n, b i = false) :
    0 < cycleMass n b ∧ cycleMass n b < n := by
  obtain ⟨i,hi,hit⟩ := h1
  obtain ⟨j,hj,hjf⟩ := h0
  have hLow : ∑ k ∈ (range n).erase i, cycleIndicator b k ≥ 0 :=
    sum_nonneg (fun k _ => (cycleIndicator_bounds b k).1)
  have hHigh : ∑ k ∈ (range n).erase j, cycleIndicator b k ≤ (n-1 : ℕ) := by
    calc
      _ ≤ ∑ _ ∈ (range n).erase j, (1 : ℤ) :=
        sum_le_sum (fun k _ => (cycleIndicator_bounds b k).2)
      _ = (n-1 : ℕ) := by simp [card_erase_of_mem (mem_range.mpr hj)]
  have hA : cycleMass n b = (∑ k ∈ (range n).erase i, cycleIndicator b k)+1 := by
    unfold cycleMass
    rw [←(range n).sum_erase_add (cycleIndicator b) (mem_range.mpr hi)]
    simp [cycleIndicator,hit]
  have hB : cycleMass n b = ∑ k ∈ (range n).erase j, cycleIndicator b k := by
    unfold cycleMass
    rw [←(range n).sum_erase_add (cycleIndicator b) (mem_range.mpr hj)]
    simp [cycleIndicator,hjf]
  omega

theorem cyclePotential_zero (n : ℕ) (b : ℕ → Bool) : cyclePotential n b n = 0 := by
  unfold cyclePotential cycleStep
  rw [sum_sub_distrib,←mul_sum]
  simp [cycleMass]

theorem cyclePotential_succ (n : ℕ) (b : ℕ → Bool) (i : ℕ) :
    cyclePotential n b (i+1) = cyclePotential n b i + cycleStep n b i := by
  simp [cyclePotential,sum_range_succ]

theorem cycleNext_lt {n i : ℕ} (hi : i<n) : cycleNext n i < n := by
  unfold cycleNext
  split <;> omega

theorem cyclePrev_lt {n i : ℕ} (hi : i<n) : cyclePrev n i < n := by
  unfold cyclePrev
  split <;> omega

theorem cycleNext_prev {n i : ℕ} (hi : i<n) : cycleNext n (cyclePrev n i) = i := by
  unfold cycleNext cyclePrev
  split <;> split <;> omega

theorem cycleStep_sign {n : ℕ} {b : ℕ → Bool} (i : ℕ)
    (hM : 0 < cycleMass n b ∧ cycleMass n b < n) :
    (b i = true → 1 ≤ cycleStep n b i) ∧
      (b i = false → cycleStep n b i ≤ -1) := by
  constructor <;> intro h <;> simp [cycleStep,cycleIndicator,h] <;> omega

theorem actualCycleRank_distinct (n : ℕ) (b : ℕ → Bool) :
    RankDistinct (range n) (actualCycleRank n b) := by
  intro i hi j hj h
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hn : 0 ≤ (n : ℤ)+1 := by omega
  have hH : cyclePotential n b i = cyclePotential n b j := by
    rcases lt_trichotomy (cyclePotential n b i) (cyclePotential n b j) with hlt | he | hgt
    · have hm := mul_le_mul_of_nonneg_left
        (show cyclePotential n b i + 1 ≤ cyclePotential n b j by omega) hn
      rw [mul_add,mul_one] at hm
      unfold actualCycleRank at h
      omega
    · exact he
    · have hm := mul_le_mul_of_nonneg_left
        (show cyclePotential n b j + 1 ≤ cyclePotential n b i by omega) hn
      rw [mul_add,mul_one] at hm
      unfold actualCycleRank at h
      omega
  unfold actualCycleRank at h
  rw [hH] at h
  omega

theorem actualCycleRank_edge {n : ℕ} {b : ℕ → Bool} (i : ℕ) (hi : i<n)
    (hM : 0 < cycleMass n b ∧ cycleMass n b < n) :
    actualCycleRank n b i < actualCycleRank n b (cycleNext n i) ↔ b i = true := by
  have hn : 0 ≤ (n : ℤ)+1 := by omega
  have hs := cycleStep_sign i hM
  by_cases hNext : i+1<n
  · simp only [cycleNext,if_pos hNext,actualCycleRank,cyclePotential_succ,mul_add]
    push_cast
    cases he : b i
    · have h := mul_le_mul_of_nonneg_left (hs.2 he) hn
      rw [mul_neg,mul_one] at h
      simp only [Bool.false_eq_true, iff_false, not_lt]
      omega
    · have h := mul_le_mul_of_nonneg_left (hs.1 he) hn
      rw [mul_one] at h
      simp only [iff_true]
      omega
  · have hin : i+1=n := by omega
    have hZero := cyclePotential_zero n b
    have hSum := cyclePotential_succ n b i
    rw [hin,hZero] at hSum
    have hPot : cyclePotential n b i = -cycleStep n b i := by omega
    have hP0 : cyclePotential n b 0 = 0 := by simp [cyclePotential]
    simp only [cycleNext,if_neg hNext,actualCycleRank,hPot,hP0,
      mul_zero,Nat.cast_zero,add_zero,mul_neg]
    cases he : b i
    · have h := mul_le_mul_of_nonneg_left (hs.2 he) hn
      rw [mul_neg,mul_one] at h
      simp only [Bool.false_eq_true,iff_false,not_lt]
      omega
    · have h := mul_le_mul_of_nonneg_left (hs.1 he) hn
      rw [mul_one] at h
      simp only [iff_true]
      omega

/-- Every nonconstant orientation of the cyclic edges is realized by
an actual injective integer-rank order; explicit prefix potential gives
a constructive acyclicity proof without a topological-sort assumption. -/
theorem actual_cycle_order_exists {n : ℕ} {b : ℕ → Bool}
    (h1 : ∃ i<n, b i = true) (h0 : ∃ i<n, b i = false) :
    ∃ F : ℕ → ℤ, RankDistinct (range n) F ∧
      ∀ i<n, F i < F (cycleNext n i) ↔ b i = true := by
  exact ⟨actualCycleRank n b,actualCycleRank_distinct n b,
    fun i hi => actualCycleRank_edge i hi (cycleMass_pos_lt h1 h0)⟩

/-- Every actual order on a cycle with at least two positions induces
a nonconstant edge bit pattern. -/
theorem actual_cycle_order_nonconstant {n : ℕ} {F : ℕ → ℤ} {b : ℕ → Bool}
    (hn : 2 ≤ n) (hF : RankDistinct (range n) F)
    (hEdge : ∀ i<n, F i < F (cycleNext n i) ↔ b i = true) :
    (∃ i<n, b i = true) ∧ (∃ i<n, b i = false) := by
  have hLast : n-1<n := by omega
  have hWrap : cycleNext n (n-1) = 0 := by
    unfold cycleNext;split <;> omega
  have hNext (i : ℕ) (hi : i+1<n) : cycleNext n i=i+1 := by
    simp [cycleNext,hi]
  constructor
  · by_contra h1
    push Not at h1
    have hDesc (i : ℕ) (hi : i<n) : F (cycleNext n i) < F i := by
      have hne : F i ≠ F (cycleNext n i) := by
        intro he
        have he' := hF i (mem_range.mpr hi) (cycleNext n i)
          (mem_range.mpr (cycleNext_lt hi)) he
        unfold cycleNext at he'
        split at he' <;> omega
      exact lt_of_le_of_ne (le_of_not_gt (fun h => h1 i hi ((hEdge i hi).mp h))) hne.symm
    have hChain (i : ℕ) (hi : i<n) : F i ≤ F 0 := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hLt : i<n := by omega
        have hd := hDesc i hLt
        rw [hNext i hi] at hd
        exact (le_of_lt hd).trans (ih hLt)
    have hBad := hDesc (n-1) hLast
    rw [hWrap] at hBad
    exact (not_lt_of_ge (hChain (n-1) hLast)) hBad
  · by_contra h0
    push Not at h0
    have hAsc (i : ℕ) (hi : i<n) : F i < F (cycleNext n i) := by
      have hb : b i = true := by
        cases h : b i
        · exact (h0 i hi h).elim
        · rfl
      exact (hEdge i hi).mpr hb
    have hChain (i : ℕ) (hi : i<n) : F 0 ≤ F i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hLt : i<n := by omega
        have hd := hAsc i hLt
        rw [hNext i hi] at hd
        exact (ih hLt).trans (le_of_lt hd)
    have hBad := hAsc (n-1) hLast
    rw [hWrap] at hBad
    exact (not_lt_of_ge (hChain (n-1) hLast)) hBad

theorem actual_cycle_order_iff_nonconstant {n : ℕ} (hn : 2 ≤ n) (b : ℕ → Bool) :
    (∃ F : ℕ → ℤ, RankDistinct (range n) F ∧
      ∀ i<n, F i < F (cycleNext n i) ↔ b i = true) ↔
    (∃ i<n, b i = true) ∧ (∃ i<n, b i = false) := by
  constructor
  · rintro ⟨F,hF,hEdge⟩
    exact actual_cycle_order_nonconstant hn hF hEdge
  · rintro ⟨h1,h0⟩
    exact actual_cycle_order_exists h1 h0

#print axioms cycleMass_pos_lt
#print axioms cyclePotential_zero
#print axioms actualCycleRank_distinct
#print axioms actualCycleRank_edge
#print axioms actual_cycle_order_exists
#print axioms actual_cycle_order_nonconstant
#print axioms actual_cycle_order_iff_nonconstant
end ParityBlock
