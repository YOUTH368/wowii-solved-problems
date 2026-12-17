import Near37Profile

namespace Wowii384b.Marking
open Finset

def high36Count (one : Bool) (i : ℕ) : ℕ := i + if one then 1 else 2

def high36Slot (one : Bool) (j : Fin 6) : ℕ := (j.val+3).choose 2 - (if one then 1 else 2)

def high36Slots (one : Bool) (m : Caps39) : Finset ℕ :=
  (caps39Alive m).image (high36Slot one)

def high36Degree (one : Bool) (m : Caps39) (i : ℕ) : ℕ :=
  let d := rankDegree (high36Count one i)
  if hd : 3 ≤ d ∧ d ≤ 8 ∧ d.choose 2 = high36Count one i then
    d + if m ⟨d-3,by omega⟩ then 1 else 0
  else min 9 d

def high36P (m : Caps39) : ℕ := 36-(caps39Alive m).card

def high36Fast (one : Bool) (m : Caps39) : ℕ :=
  let p := high36P m
  let k := alwaysK p
  (∑ i : Fin 36, if i.val ∈ high36Slots one m then 0
    else fastNominal p (high36Degree one m i.val) k) +
  (∑ j ∈ caps39Alive m, fastAlwaysCenter p (j.val+3) k) +
  (if one then (fastCapOne p 3 k - fastNominal p 3 k) + caps39High m * capMinGain p k else 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem high36Fast_score :
    ∀ (one : Bool) (m : Caps39),
      (fastChoose (high36P m) (alwaysK (high36P m))) * 18 < high36Fast one m := by
  decide +kernel

theorem high36_score (one : Bool) (m : Caps39) :
    let p := high36P m
    let k := alwaysK p
    p.choose k * 18 <
      (∑ i : Fin 36, if i.val ∈ high36Slots one m then 0
        else nominalNumerator p (high36Degree one m i.val) k) +
      (∑ j ∈ caps39Alive m, alwaysCenterNumerator p (j.val+3) k) +
      (if one then (oneFixedNumerator p 3 k - nominalNumerator p 3 k) +
        caps39High m * capMinGain p k else 0) := by
  simpa only [high36Fast,fastChoose_eq,fastNominal_eq,fastAlwaysCenter_eq,fastCapOne_eq]
    using high36Fast_score one m

theorem high36_degree_bounds (one : Bool) (m : Caps39) (i : Fin 36) :
    3 ≤ high36Degree one m i.val ∧ high36Degree one m i.val ≤ 9 := by
  unfold high36Degree
  dsimp only
  split
  · rename_i h
    split <;> omega
  · have hh : 3 ≤ rankDegree (high36Count one i.val) := by
      have hSmall : high36Count one i.val < 38 := by
        have hi := i.isLt
        cases one <;> simp [high36Count] <;> omega
      have hAll : ∀ j : Fin 38, 3 ≤ rankDegree j.val := by decide +kernel
      exact hAll ⟨_,hSmall⟩
    omega

set_option maxRecDepth 14000 in
theorem high36_slot_info :
  ∀ (one : Bool) (j : Fin 6), high36Slot one j < 36 ∧
    high36Count one (high36Slot one j) = (j.val+3).choose 2 ∧
    rankDegree (high36Count one (high36Slot one j)) = j.val+3 := by decide +kernel

theorem high36_slot_injective (one : Bool) : Function.Injective (high36Slot one) := by
  intro j l h
  apply Wowii384b.Kernel.caps39Rank_inj
  have hx := (high36_slot_info one j).2.1
  rw [h,(high36_slot_info one l).2.1] at hx
  simp only [caps39Rank,hx]

#print axioms high36Fast_score
end Wowii384b.Marking
