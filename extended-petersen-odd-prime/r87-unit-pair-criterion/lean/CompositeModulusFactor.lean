import CompositeExceptionalGrouping

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

namespace CompositeModulusFactor
open Finset CompositeSupportBridge CompositeExceptionalGrouping CompositeReserveCompletion

theorem exceptional_modulus_odd_multiple (n k : ℕ)
    (hn : n=4*k+1)
    (hP : ∀ p, p∈P4 ↔ p.Prime ∧ p∣n) :
    ∃ q : ℕ, n=5005*(2*q+1) := by
  have h5 : 5∣n := ((hP 5).mp (by decide)).2
  have h7 : 7∣n := ((hP 7).mp (by decide)).2
  have h11 : 11∣n := ((hP 11).mp (by decide)).2
  have h13 : 13∣n := ((hP 13).mp (by decide)).2
  have h35 : 35∣n := (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h7
  have h385 : 385∣n := (show Nat.Coprime 35 11 by decide).mul_dvd_of_dvd_of_dvd h35 h11
  have h5005 : 5005∣n := (show Nat.Coprime 385 13 by decide).mul_dvd_of_dvd_of_dvd h385 h13
  obtain ⟨t,ht⟩ := h5005
  have hnodd : n%2=1 := by omega
  have htodd : t%2=1 := by
    rw [ht,Nat.mul_mod] at hnodd
    change (1*(t%2))%2=1 at hnodd
    simpa only [Nat.one_mul,Nat.mod_mod] using hnodd
  have hte : t=2*(t/2)+1 := by omega
  exact ⟨t/2,ht.trans (congrArg (fun a : ℕ => 5005*a) hte)⟩

theorem exceptional_grouping_actual (k : ℕ) (X : Finset ℕ)
    (hX : X⊆Icc 1 (2*k)) (hk : X.card=k)
    (hP : ∀ p, p∈P4 ↔ p.Prime ∧ p∣(4*k+1)) :
    Grouping (support P4) X (k%2) := by
  obtain ⟨q,hq⟩ := exceptional_modulus_odd_multiple (4*k+1) k rfl hP
  have hf : (5005*(2*q+1)-1)/2=2*k := by rw [← hq]; omega
  have hs : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2) := by rw [hf]; exact hX
  exact exceptional_grouping q k X hq.symm hs hk hP

#print axioms exceptional_modulus_odd_multiple
#print axioms exceptional_grouping_actual
end CompositeModulusFactor
