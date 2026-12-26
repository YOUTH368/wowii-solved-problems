/- SPDX-License-Identifier: MIT -/
import EvenEPGDependentCount
set_option warningAsError true
namespace EvenEPG

theorem freeFirst_interval {h : ℤ} (hh : 1 ≤ h) :
    freeFirst h = Finset.Icc (h/3) (h-1) := by
  ext j
  rw [mem_freeFirst,Finset.mem_Icc]
  omega

theorem freeSecond_interval {h : ℤ} (hh : 1 ≤ h) :
    freeSecond h = Finset.Icc ((2*h+2)/3+1) h := by
  ext i
  rw [mem_freeSecond,Finset.mem_Icc]
  omega

theorem dependentFirst_interval {h : ℤ} (hh : 1 ≤ h) :
    dependentFirst h = Finset.Icc ((2*h+2)/9) (h/3-1) := by
  ext j
  rw [mem_dependentFirst,Finset.mem_Icc]
  omega

theorem freeFirst_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (freeFirst (h:ℤ)).card = h-h/3 := by
  rw [freeFirst_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

theorem freeSecond_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (freeSecond (h:ℤ)).card = h-(2*h+2)/3 := by
  rw [freeSecond_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

theorem dependentFirst_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (dependentFirst (h:ℤ)).card = h/3-(2*h+2)/9 := by
  rw [dependentFirst_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

variable (h : ℕ) [Fact (4*(2*h)+1).Prime]

/-- Exact closed numerical cardinal of the dependent-swap family. -/
theorem finiteDependentFamily_closed_card (hh : 1 ≤ h) :
    (finiteDependentFamily h).card =
      2^(h-h/3) * (2^(h-(2*h+2)/3-(h/3-(2*h+2)/9))*3^(h/3-(2*h+2)/9)) := by
  rw [finiteDependentFamily_card h hh,freeFirst_card_nat hh,freeSecond_card_nat hh,
    dependentFirst_card_nat hh]

/-- With the actual interval counts, there are exactly h independent bits
before the d of them are replaced by ternary paired choices. -/
theorem finiteDependentFamily_simple_card (hh : 1 ≤ h) :
    let d := h/3-(2*h+2)/9
    (finiteDependentFamily h).card = 2^(h-d)*3^d := by
  dsimp
  rw [finiteDependentFamily_closed_card h hh]
  have he : (h-h/3)+(h-(2*h+2)/3-(h/3-(2*h+2)/9))=h-(h/3-(2*h+2)/9) := by omega
  rw [← mul_assoc,← pow_add,he]

theorem succ_le_twoPow (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    omega

/-- A wholly elementary exact numerical bound, uniform for h≥1000. -/
theorem dependent_pow_dominates {h : ℕ} (hh : 1000 ≤ h) :
    let d := h/3-(2*h+2)/9
    2^d*(2*(8*h)) < 3^d := by
  dsimp
  let d := h/3-(2*h+2)/9
  change 2^d*(2*(8*h)) < 3^d
  let t := h/100
  have ht : 10 ≤ t := by dsimp [t]; omega
  have hdt : 10*t ≤ d := by dsimp [t,d]; omega
  have htq : t+20 ≤ 5*t := by omega
  have hr : 2*(8*h) < 2^(5*t) := by
    calc
      2*(8*h) < (t+1)*2^20 := by dsimp [t]; omega
      _ ≤ 2^t*2^20 := Nat.mul_le_mul_right _ (succ_le_twoPow t)
      _ = 2^(t+20) := (pow_add _ _ _).symm
      _ ≤ 2^(5*t) := Nat.pow_le_pow_right (by decide) htq
  have hp0 : (2^10*2^5:ℕ) ≤ 3^10 := by decide
  have hp := Nat.pow_le_pow_left hp0 t
  simp only [mul_pow, ← pow_mul] at hp
  have hu : 2^(d-10*t) ≤ 3^(d-10*t) := Nat.pow_le_pow_left (by decide) _
  have hmul := Nat.mul_le_mul hp hu
  have hsum : 10*t+(d-10*t)=d := by omega
  have hlarge : 2^d*2^(5*t) ≤ 3^d := by
    calc
      2^d*2^(5*t) = (2^(10*t)*2^(5*t))*2^(d-10*t) := by
        have he : (2:ℕ)^d=2^(10*t)*2^(d-10*t) := by rw [← pow_add,hsum]
        rw [he]
        ac_rfl
      _ ≤ 3^(10*t)*3^(d-10*t) := hmul
      _ = 3^d := by rw [← pow_add,hsum]
  exact (Nat.mul_lt_mul_of_pos_left hr (by positivity)).trans_le hlarge

/-- For every sufficiently large parameter, the actual counted connection sets
outnumber the conservative 2^h·2(8h) union bound for balanced multiplier orbits.
The external isomorphism theorem itself is not formalized here. -/
theorem finiteDependentFamily_gt_balanced_bound (hh : 1000 ≤ h) :
    2^h*(2*(8*h)) < (finiteDependentFamily h).card := by
  rw [finiteDependentFamily_simple_card h (by omega)]
  let d := h/3-(2*h+2)/9
  change 2^h*(2*(8*h)) < 2^(h-d)*3^d
  have hd : d ≤ h := by dsimp [d]; omega
  have hs : h-d+d=h := by omega
  have hp := dependent_pow_dominates hh
  change 2^d*(2*(8*h)) < 3^d at hp
  calc
    2^h*(2*(8*h)) = 2^(h-d)*(2^d*(2*(8*h))) := by
      have he : (2:ℕ)^h = 2^(h-d)*2^d := by rw [← pow_add,hs]
      rw [he]
      ac_rfl
    _ < 2^(h-d)*3^d := Nat.mul_lt_mul_of_pos_left hp (by positivity)

#print axioms freeFirst_interval
#print axioms freeSecond_interval
#print axioms dependentFirst_interval
#print axioms freeFirst_card_nat
#print axioms freeSecond_card_nat
#print axioms dependentFirst_card_nat
#print axioms finiteDependentFamily_closed_card
#print axioms finiteDependentFamily_simple_card
#print axioms dependent_pow_dominates
#print axioms finiteDependentFamily_gt_balanced_bound
end EvenEPG
