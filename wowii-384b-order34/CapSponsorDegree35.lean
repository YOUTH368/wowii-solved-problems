import CapSponsorRank35

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A degree-d center with q missing pairs has at most q genuinely good
neighbors of degree at most d if the triangle counts at the center and
its neighbors are distinct. The count interval already contains the center. -/
theorem capGood_low_degree_card (G : SimpleGraph V) (c : V)
    (hInj : Set.InjOn (triangleCount G) (↑(insert c (cutNbrs G c)) : Set V)) :
    (((cutNbrs G c)\capBadVertices G c).filter
      (fun v => (cutNbrs G v).card≤(cutNbrs G c).card)).card≤(capMissingPairs G c).card := by
  classical
  let N := cutNbrs G c
  let q := (capMissingPairs G c).card
  let d := N.card
  let A := (N\capBadVertices G c).filter (fun v => (cutNbrs G v).card≤d)
  let F := insert c A
  let b := d.choose 2-q
  have hq : q≤d.choose 2 := by
    change (capMissingPairs G c).card≤(cutNbrs G c).card.choose 2
    rw [capMissingPairs_card]
    exact Nat.sub_le _ _
  have hBc : triangleCount G c=b := by
    have hU := triangleCount_le_choose_cutNbrs G c
    have hqEq := capMissingPairs_card G c
    change q=d.choose 2-triangleCount G c at hqEq
    change triangleCount G c≤d.choose 2 at hU
    change triangleCount G c=d.choose 2-q
    omega
  have hInterval (v : V) (hv : v∈F) : b≤triangleCount G v ∧ triangleCount G v≤d.choose 2 := by
    rcases mem_insert.mp hv with rfl | he
    · rw [hBc]
      exact ⟨le_rfl,Nat.sub_le _ _⟩
    · obtain ⟨hG,hD⟩ := mem_filter.mp he
      obtain ⟨hN,hNo⟩ := mem_sdiff.mp hG
      exact ⟨capGoodNeighbor_triangle_lower G c v hN hNo,
        (triangleCount_le_choose_cutNbrs G v).trans (Nat.choose_le_choose 2 hD)⟩
  let f (v : V) := triangleCount G v-b
  have hR : F.image f⊆Finset.range (q+1) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hb := hInterval v hv
    apply mem_range.mpr
    change triangleCount G v-b<q+1
    change d.choose 2-q≤triangleCount G v ∧ triangleCount G v≤d.choose 2 at hb
    change triangleCount G v-(d.choose 2-q)<q+1
    omega
  have hFS : F⊆insert c N := insert_subset_insert c ((filter_subset _ _).trans sdiff_subset)
  have hF : Set.InjOn f (F : Set V) := by
    intro x hx y hy he
    apply hInj (hFS hx) (hFS hy)
    have h1 := (hInterval x hx).1
    have h2 := (hInterval y hy).1
    change triangleCount G x-b=triangleCount G y-b at he
    omega
  have hcA : c∉A := fun h => G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp (mem_filter.mp h).1).1)
  have h := card_le_card hR
  rw [card_image_of_injOn hF,card_range] at h
  change (insert c A).card≤q+1 at h
  rw [card_insert_of_notMem hcA] at h
  change A.card≤q
  omega

theorem capGood_degree_upgrade_card (G : SimpleGraph V) (c : V)
    (hInj : Set.InjOn (triangleCount G) (↑(insert c (cutNbrs G c)) : Set V)) :
    (cutNbrs G c).card-3*(capMissingPairs G c).card ≤
      (((cutNbrs G c)\capBadVertices G c).filter
        (fun v => (cutNbrs G c).card<(cutNbrs G v).card)).card := by
  classical
  let N := cutNbrs G c
  let S := N\capBadVertices G c
  have hB := capBadVertices_card_le G c
  have hL := capGood_low_degree_card G c hInj
  have hS : S.card=N.card-(capBadVertices G c).card := card_sdiff_of_subset (capBadVertices_subset G c)
  have h := card_filter_add_card_filter_not (s := S) (p := fun v => (cutNbrs G v).card≤N.card)
  simp only [not_le] at h
  change (S.filter (fun v => (cutNbrs G v).card≤N.card)).card≤_ at hL
  change N.card-3*(capMissingPairs G c).card≤(S.filter (fun v => N.card<(cutNbrs G v).card)).card
  omega

#print axioms capGood_low_degree_card
#print axioms capGood_degree_upgrade_card
end Wowii384b.Kernel
