/- SPDX-License-Identifier: MIT -/
import ThreeMPartition
namespace ThreeMHighTotient
open Finset ThreeMInventory ThreeMSelected ThreeMBlocks ThreeMPartition

theorem Q_le_C {m : ℕ} (ho : Odd m) (hm : 0<m) : Q m≤(C m).card := by
  rw [←selected_Q_eq ho hm,C_sum]
  unfold hostOdd
  calc
    ((J m).filter (fun d => (Cclass m d).card%2=1)).card =
      ∑ d∈(J m).filter (fun d => (Cclass m d).card%2=1),1 := by simp
    _ ≤ ∑ d∈(J m).filter (fun d => (Cclass m d).card%2=1),(Cclass m d).card := by
      apply sum_le_sum
      intro d hd
      have := (mem_filter.mp hd).2
      omega
    _ ≤ ∑ d∈J m,(Cclass m d).card := sum_le_sum_of_subset (filter_subset _ _)

theorem high_totient_arithmetic {m : ℕ} (ho : Odd m) (hm : 1<m)
    (h : 5*m≤6*m.totient) : 4*m<5*m.totient ∧ 4*m+2*Q m≤5*m.totient+2 := by
  have hQ := Q_le_C ho (by omega)
  have hC := C_count ho hm
  omega

theorem high_totient_partition {m k : ℕ} (X : Finset ℕ)
    (ho : Odd m) (hm : 1<m) (h3 : ¬3∣m) (hn : 3*m=4*k+1)
    (h : 5*m≤6*m.totient) (hX : X⊆ThreeMClassCount.host (n m))
    (hcard : X.card=k) : Partition (n m) X :=
  keyed_partition X ho hm h3 hn (high_totient_arithmetic ho hm h).1
    (high_totient_arithmetic ho hm h).2 hX hcard

#print axioms Q_le_C
#print axioms high_totient_arithmetic
#print axioms high_totient_partition
end ThreeMHighTotient
