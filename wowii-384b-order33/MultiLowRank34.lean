import LowNeighborsBudget34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eligible fixed neighbors add their full count to the rank-induced degree
lower bound, but only their positive triangle incidences to the triangle bound. -/
theorem low_neighbors_rank_degree (G : SimpleGraph V) (v : V) (L : Finset V) (r : ℕ)
    (hL : L⊆cutNbrs G v) (hD : ∀ z∈L, (cutNbrs G z).card≤2)
    (hr : r≤triangleCount G v) (hr52 : r<52) :
    let b := (L.filter (fun z => (cutNbrs G z).card=2)).card
    let d := (cutNbrs G v).card
    (b<r → L.card+2≤d) ∧ (b+2≤r → L.card+rankDegree (r-b)≤d) := by
  classical
  dsimp only
  let F := L.filter (fun z => (cutNbrs G z).card=2)
  let d := (cutNbrs G v).card
  have hLcard : L.card≤d := card_le_card hL
  have hSum : (∑ z∈L,((cutNbrs G z).card-1))=F.card := by
    have he (z : V) (hz : z∈L) :
        (cutNbrs G z).card-1=(if (cutNbrs G z).card=2 then 1 else 0) := by
      have hh := hD z hz
      split <;> omega
    rw [sum_congr rfl he,←sum_filter]
    simp [F]
  have hR := hr.trans (triangle_count_le_of_low_neighbors G v L hL)
  rw [hSum] at hR
  change r≤(d-L.card).choose 2+F.card at hR
  change (F.card<r → L.card+2≤d) ∧ (F.card+2≤r → L.card+rankDegree (r-F.card)≤d)
  constructor
  · intro h
    by_contra hN
    have h2 : d-L.card<2 := by omega
    rw [Nat.choose_eq_zero_of_lt h2] at hR
    omega
  · intro h
    have h3 : 3≤d-L.card := by
      by_contra hN
      have he := Nat.choose_le_choose 2 (show d-L.card≤2 by omega)
      change (d-L.card).choose 2≤1 at he
      omega
    have hh := rank_degree_lower (r-F.card) (d-L.card) (by omega) h3 (by omega)
    omega

#print axioms low_neighbors_rank_degree
end Wowii384b.Kernel

