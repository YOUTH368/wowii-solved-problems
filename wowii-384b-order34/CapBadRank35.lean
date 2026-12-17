import CapSponsorRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Endpoint of the unique near-cap defect still has the full
(d−1)-clique witness from the center and its other neighbors. -/
theorem oneDefect_bad_triangle_lower (G : SimpleGraph V) (c w : V)
    (hq : (capMissingPairs G c).card≤1) (hw : w∈capBadVertices G c) :
    ((cutNbrs G c).card-1).choose 2≤triangleCount G w := by
  classical
  let N := cutNbrs G c
  obtain ⟨B,hB,hwB⟩ := mem_biUnion.mp hw
  have hMissing : capMissingPairs G c={B} := by
    have hs : ({B} : Finset (Finset V))⊆capMissingPairs G c := singleton_subset_iff.mpr hB
    exact (eq_of_subset_of_card_le hs (by simpa only [card_singleton] using hq)).symm
  have hBT := mem_powersetCard.mp (mem_sdiff.mp hB).1
  let S := insert c (N\B)
  have hcN : c∉N := fun h => G.irrefl (mem_cutNbrs.mp h)
  have hcS : c∉N\B := fun h => hcN (mem_sdiff.mp h).1
  have hN2 : 2≤N.card := by
    have h := card_le_card hBT.1
    rw [hBT.2] at h
    exact h
  have hSc : S.card=N.card-1 := by
    rw [card_insert_of_notMem hcS,card_sdiff_of_subset hBT.1,hBT.2]
    change 2≤N.card at hN2
    change N.card-2+1=N.card-1
    omega
  have hwN : w∈N := hBT.1 hwB
  have hPair {a b : V} (ha : a∈N) (hb : b∈N) (hne : a≠b) (hn : ¬G.Adj a b) :
      ({a,b} : Finset V)=B := by
    have h := pair_mem_capMissingPairs G c ha hb hne hn
    rw [hMissing] at h
    exact mem_singleton.mp h
  have hS : S⊆cutNbrs G w := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact mem_cutNbrs.mpr (mem_cutNbrs.mp hwN).symm
    · obtain ⟨haN,haB⟩ := mem_sdiff.mp ha'
      have hne : w≠a := fun h => haB (h ▸ hwB)
      apply mem_cutNbrs.mpr
      by_contra hn
      exact haB ((hPair hwN haN hne hn) ▸ mem_insert_of_mem (mem_singleton_self _))
  have hCl : G.IsClique (↑(insert w S) : Set V) := by
    intro a ha b hb hab
    change a∈insert w S at ha
    change b∈insert w S at hb
    rcases mem_insert.mp ha with haW | ha
    · subst a
      exact mem_cutNbrs.mp (hS ((mem_insert.mp hb).resolve_left (Ne.symm hab)))
    · rcases mem_insert.mp hb with hbW | hb
      · subst b
        exact (mem_cutNbrs.mp (hS ha)).symm
      · rcases mem_insert.mp ha with haC | ha
        · subst a
          exact mem_cutNbrs.mp ((mem_sdiff.mp ((mem_insert.mp hb).resolve_left (Ne.symm hab))).1)
        · rcases mem_insert.mp hb with hbC | hb
          · subst b
            exact (mem_cutNbrs.mp (mem_sdiff.mp ha).1).symm
          · by_contra hn
            exact (mem_sdiff.mp ha).2 ((hPair (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab hn) ▸
              mem_insert_self _ _)
  have hwS : w∉S := fun h => G.irrefl (mem_cutNbrs.mp (hS h))
  have hL := clique_triangle_lower G (insert w S) w (mem_insert_self _ _) hCl
  rw [card_insert_of_notMem hwS, Nat.add_sub_cancel, hSc] at hL
  exact hL

theorem oneDefect_bad_rank_lower (G : SimpleGraph V) {n : ℕ} (e : Fin n → V)
    (hOrder : StrictMono (fun i => triangleCount G (e i))) (i j : Fin n)
    (hq : (capMissingPairs G (e i)).card≤1) (hw : e j∈capBadVertices G (e i))
    (hd : 2≤(cutNbrs G (e i)).card) :
    i.val-((cutNbrs G (e i)).card-2)≤j.val := by
  let d := (cutNbrs G (e i)).card
  have h := oneDefect_bad_triangle_lower G (e i) (e j) hq hw
  have hQ : (capMissingPairs G (e i)).card=1 := by
    obtain ⟨B,hB,_⟩ := mem_biUnion.mp hw
    have hP := card_pos.mpr ⟨B,hB⟩
    omega
  have hc := capMissingPairs_card G (e i)
  change (capMissingPairs G (e i)).card=d.choose 2-triangleCount G (e i) at hc
  rw [hQ] at hc
  have hPas : d.choose 2=(d-1).choose 2+(d-1) := by
    calc
      _ = (d-1+1).choose 2 := by congr 1; change 2≤d at hd; omega
      _ = _ := by rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]
  by_cases he : j ≤ i
  · have hGap := strictMono_fin_gap (fun a => triangleCount G (e a)) hOrder j i he
    change triangleCount G (e j)+(i.val-j.val)≤triangleCount G (e i) at hGap
    change (d-1).choose 2≤triangleCount G (e j) at h
    change i.val-(d-2)≤j.val
    omega
  · have hhi : i.val≤j.val := Fin.le_def.mp (le_of_lt (lt_of_not_ge he))
    omega

#print axioms oneDefect_bad_triangle_lower
#print axioms oneDefect_bad_rank_lower
end Wowii384b.Kernel
