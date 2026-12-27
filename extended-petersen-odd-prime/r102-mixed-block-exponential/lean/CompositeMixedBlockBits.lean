/- SPDX-License-Identifier: MIT -/
import CompositeWholeBlockRanks
import CompositeIsolatedRankLayers

namespace CompositeMixedBlockBits
open Finset CompositeWholeBlockRanks CompositeIsolatedRankLayers CompositeIsolatedReserve

def badBlock (k j : ℕ) : Prop :=
  3 ∣ (4*k+1) ∧ (k-2*j-1)%3=2

instance (k j : ℕ) : Decidable (badBlock k j) := by unfold badBlock; infer_instance

theorem short_pair_coprime (k i : ℕ) :
    (4*k+1).gcd ((2*i).gcd (2*(i+1)-1))=1 := by
  have h : (2*i).gcd (2*(i+1)-1)=1 := by
    rw [show 2*(i+1)-1=1+2*i by omega,Nat.gcd_add_self_right]
    simp
  rw [h,Nat.gcd_one_right]

/-- The longer mixed pair differs by exactly three, so its only possible
common prime is three. Both directions are divisible by three exactly
when the lower positive rank is two modulo three. -/
theorem long_pair_coprime_iff (k i : ℕ) (hi : 0 < i) :
    (4*k+1).gcd ((2*i-1).gcd (2*(i+1)))=1 ↔
      ¬(3 ∣ (4*k+1) ∧ i%3=2) := by
  constructor
  · intro h hb
    have hd1 : 3∣(2*i-1) := Nat.dvd_of_mod_eq_zero (by omega)
    have hd2 : 3∣(2*(i+1)) := Nat.dvd_of_mod_eq_zero (by omega)
    have hd := Nat.dvd_gcd hb.1 (Nat.dvd_gcd hd1 hd2)
    rw [h] at hd
    omega
  · intro h
    by_contra! hnc
    have hnc' : ¬(4*k+1).Coprime ((2*i-1).gcd (2*(i+1))) := hnc
    obtain ⟨p,hp,hpn,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc'
    have h1 := hpg.trans (Nat.gcd_dvd_left _ _)
    have h2 := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp3 : p∣3 := by
      have hd := Nat.dvd_sub h2 h1
      rwa [show 2*(i+1)-(2*i-1)=3 by omega] at hd
    have he : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one
    subst p
    exact h ⟨hpn,by have hz:=Nat.mod_eq_zero_of_dvd h1; omega⟩

theorem mixed_block_iff (k j : ℕ) (T : Finset ℕ) (hj : j < k/2) :
    (∀ b : Bool, (4*k+1).gcd
      ((switchedLength T b (k-2*j-1)).gcd (switchedLength T b (k-2*j)))=1) ↔
      (badBlock k j → (k-2*j-1∈T ↔ k-2*j∈T)) := by
  let i := k-2*j-1
  have hi : 0 < i := by dsimp [i]; omega
  have hsu : k-2*j=i+1 := by dsimp [i]; omega
  have hsame0 : (4*k+1).gcd ((2*i).gcd (2*(i+1)))=1 := by
    simpa using pair_folded_coprime k i (i+1) 0 hi (by omega) (by omega) (by decide)
  have hsame1 : (4*k+1).gcd ((2*i-1).gcd (2*(i+1)-1))=1 :=
    pair_folded_coprime k i (i+1) 1 hi (by omega) (by omega) (by decide)
  have hshort := short_pair_coprime k i
  have hlong := long_pair_coprime_iff k i hi
  change (∀ b : Bool,(4*k+1).gcd
      ((switchedLength T b i).gcd (switchedLength T b (k-2*j)))=1) ↔
      (badBlock k j → (i∈T ↔ k-2*j∈T))
  rw [hsu]
  have hbad : badBlock k j ↔ 3 ∣ (4*k+1) ∧ i%3=2 := Iff.rfl
  by_cases h1 : i∈T <;> by_cases h2 : i+1∈T
  · constructor
    · intro _ _; simp [h1,h2]
    · intro _ b
      cases b <;> simp [switchedLength,h1,h2,hsame0,hsame1]
  · constructor
    · intro h hb
      have he := h true
      have hh : (4*k+1).gcd ((2*i-1).gcd (2*(i+1)))=1 := by simpa [switchedLength,h1,h2] using he
      exact False.elim ((hlong.mp hh) (hbad.mp hb))
    · intro h b
      have hn : ¬(3 ∣ (4*k+1) ∧ i%3=2) := by
        intro hb
        exact h2 ((h (hbad.mpr hb)).mp h1)
      have hh := hlong.mpr hn
      cases b <;> simp [switchedLength,h1,h2,hshort,hh]
  · constructor
    · intro h hb
      have he := h false
      have hh : (4*k+1).gcd ((2*i-1).gcd (2*(i+1)))=1 := by simpa [switchedLength,h1,h2] using he
      exact False.elim ((hlong.mp hh) (hbad.mp hb))
    · intro h b
      have hn : ¬(3 ∣ (4*k+1) ∧ i%3=2) := by
        intro hb
        exact h1 ((h (hbad.mpr hb)).mpr h2)
      have hh := hlong.mpr hn
      cases b <;> simp [switchedLength,h1,h2,hshort,hh]
  · constructor
    · intro _ _; simp [h1,h2]
    · intro _ b
      cases b <;> simp [switchedLength,h1,h2,hsame0,hsame1]

theorem mixed_block_compatible (k j : ℕ) (T : Finset ℕ) (hj : j < k/2)
    (hbad : badBlock k j → (k-2*j-1∈T ↔ k-2*j∈T)) (b : Bool) :
    (4*k+1).gcd ((switchedLength T b (k-2*j-1)).gcd (switchedLength T b (k-2*j)))=1 :=
  (mixed_block_iff k j T hj).mpr hbad b

#print axioms short_pair_coprime
#print axioms long_pair_coprime_iff
#print axioms mixed_block_iff
#print axioms mixed_block_compatible
end CompositeMixedBlockBits
