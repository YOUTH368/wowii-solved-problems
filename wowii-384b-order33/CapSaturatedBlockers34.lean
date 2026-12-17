import CapBlockers34

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem capBlockers_card_pos_of_bad (G : SimpleGraph V) (c w : V)
    (hw : w∈capBadVertices G c) : 0<(capBlockers G c w).card := by
  rw [capBlockers_card G c w (capBadVertices_subset G c hw)]
  obtain ⟨A,hA,hwA⟩ := mem_biUnion.mp hw
  exact card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,hwA⟩⟩

theorem capBlockers_card_sum (G : SimpleGraph V) (c : V) :
    (∑ w∈capBadVertices G c,(capBlockers G c w).card)=2*(capMissingPairs G c).card := by
  classical
  let M := capMissingPairs G c
  let B := capBadVertices G c
  have h (w : V) (hw : w∈B) :
      (capBlockers G c w).card=∑ A∈M,if w∈A then 1 else 0 := by
    rw [capBlockers_card G c w (capBadVertices_subset G c hw),←sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one,M]
  have hS (A : Finset V) (hA : A∈M) : (∑ w∈B,if w∈A then (1:ℕ) else 0)=2 := by
    rw [←sum_filter]
    have hAB : B.filter (fun w=>w∈A)=A := by
      ext w
      exact ⟨fun hw=>(mem_filter.mp hw).2,fun hw=>mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨A,hA,hw⟩,hw⟩⟩
    rw [hAB,sum_const,smul_eq_mul,mul_one]
    exact (mem_powersetCard.mp (mem_sdiff.mp hA).1).2
  rw [sum_congr rfl h,sum_comm,sum_congr rfl hS,sum_const,smul_eq_mul,Nat.mul_comm]

/-- When all defect endpoints are distinct, the nominal center can have
many missing pairs but each bad endpoint still has exactly one blocker. -/
theorem capBlockers_card_one_of_saturated (G : SimpleGraph V) (c w : V)
    (hSat : (capBadVertices G c).card=2*(capMissingPairs G c).card)
    (hw : w∈capBadVertices G c) : (capBlockers G c w).card=1 := by
  classical
  let B := capBadVertices G c
  have hTot := capBlockers_card_sum G c
  rw [←hSat] at hTot
  have hLe : (B.erase w).card≤∑ z∈B.erase w,(capBlockers G c z).card := by
    calc
      _ = ∑ _z∈B.erase w,(1:ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun z hz => capBlockers_card_pos_of_bad G c z (mem_erase.mp hz).2)
  have hPart : (∑ z∈B.erase w,(capBlockers G c z).card)+(capBlockers G c w).card=B.card := by
    rw [sum_erase_add _ _ hw]
    exact hTot
  rw [card_erase_of_mem hw] at hLe
  have hW := capBlockers_card_pos_of_bad G c w hw
  have hB := card_pos.mpr ⟨w,hw⟩
  change 0<B.card at hB
  change B.card-1≤_ at hLe
  omega

#print axioms capBlockers_card_sum
#print axioms capBlockers_card_one_of_saturated
end Wowii384b.Kernel

