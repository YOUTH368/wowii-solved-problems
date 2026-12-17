import CapBlockers34
import CapSponsorRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem capGoodNeighbor_count_ge_center (G : SimpleGraph V) (c w : V)
    (hw : w∈cutNbrs G c) (hGood : w∉capBadVertices G c) :
    triangleCount G c≤triangleCount G w := by
  have hl := capGoodNeighbor_triangle_lower G c w hw hGood
  have he := capMissingPairs_card G c
  have hu := triangleCount_le_choose_cutNbrs G c
  omega

/-- The count bound is exact at the center: a genuinely good neighbor
cannot precede the center in a strictly increasing triangle-count order. -/
theorem capGoodNeighbor_rank_strictly_later (G : SimpleGraph V) {n : ℕ} (e : Fin n → V)
    (hOrder : StrictMono (fun i => triangleCount G (e i))) (i j : Fin n)
    (hw : e j∈cutNbrs G (e i)) (hGood : e j∉capBadVertices G (e i)) :
    i<j := by
  have h := capGoodNeighbor_count_ge_center G (e i) (e j) hw hGood
  rcases lt_trichotomy i j with h' | rfl | h'
  · exact h'
  · exact (G.irrefl (mem_cutNbrs.mp hw)).elim
  · have hh := hOrder h'
    exact (not_lt_of_ge h hh).elim

theorem capBlockers_count_drop (G : SimpleGraph V) (c w : V)
    (hw : w∈cutNbrs G c) :
    let d := (cutNbrs G c).card
    let a := (capBlockers G c w).card
    triangleCount G c≤triangleCount G w+(d.choose 2-(d-a).choose 2-a) := by
  dsimp only
  let d := (cutNbrs G c).card
  let a := (capBlockers G c w).card
  let q := (capMissingPairs G c).card
  have ha : a≤q := by
    rw [show a=(capBlockers G c w).card from rfl,capBlockers_card G c w hw]
    exact card_le_card (filter_subset _ _)
  have hl := capBlockers_triangle_lower G c w hw
  have he := capMissingPairs_card G c
  have hu := triangleCount_le_choose_cutNbrs G c
  change (d-a).choose 2-(q-a)≤triangleCount G w at hl
  change q=d.choose 2-triangleCount G c at he
  change triangleCount G c≤d.choose 2 at hu
  change triangleCount G c≤triangleCount G w+(d.choose 2-(d-a).choose 2-a)
  omega

theorem capBlockers_bad_rank_lower (G : SimpleGraph V) {n : ℕ} (e : Fin n → V)
    (hOrder : StrictMono (fun i => triangleCount G (e i))) (i j : Fin n)
    (hw : e j∈cutNbrs G (e i)) :
    let d := (cutNbrs G (e i)).card
    let a := (capBlockers G (e i) (e j)).card
    i.val-(d.choose 2-(d-a).choose 2-a)≤j.val := by
  dsimp only
  have h := capBlockers_count_drop G (e i) (e j) hw
  dsimp only at h
  by_cases hj : j ≤ i
  · have hh := strictMono_fin_gap (fun k=>triangleCount G (e k)) hOrder j i hj
    change triangleCount G (e j)+(i.val-j.val)≤triangleCount G (e i) at hh
    omega
  · have hij : i.val≤j.val := Fin.le_def.mp (le_of_lt (lt_of_not_ge hj))
    exact (Nat.sub_le _ _).trans hij

#print axioms capGoodNeighbor_rank_strictly_later
#print axioms capBlockers_bad_rank_lower
end Wowii384b.Kernel

