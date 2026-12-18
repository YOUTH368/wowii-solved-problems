/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_p3_degree_three_high_avoids_pendant_support
    (G : SimpleGraph V) {r z : V}
    (hr : (cutNbrs G r).card=3) (hτ : 2≤triangleCount G r)
    (hz : cutNbrs G z={r}) : False := by
  classical
  let N := cutNbrs G r
  have hzN : z∈N := mem_cutNbrs.mpr (mem_cutNbrs.mp (hz.symm ▸ mem_singleton_self r)).symm
  have hrN : r∉N := fun he=>(mem_cutNbrs.mp he).ne rfl
  have hsub : oddEdgePairs G N ⊆ oddEdgePairs G (N.erase z) := by
    intro x hx
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := (odd_mem_edgePairs G N x).mp hx
    have hna : a≠z := by
      intro h
      have hh : b∈cutNbrs G z := mem_cutNbrs.mpr (h ▸ hab)
      rw [hz] at hh
      exact hrN (mem_singleton.mp hh ▸ hb)
    have hnb : b≠z := by
      intro h
      have hh : a∈cutNbrs G z := mem_cutNbrs.mpr (h ▸ hab.symm)
      rw [hz] at hh
      exact hrN (mem_singleton.mp hh ▸ ha)
    exact (odd_mem_edgePairs G _ _).mpr ⟨a,b,mem_erase.mpr ⟨hna,ha⟩,
      mem_erase.mpr ⟨hnb,hb⟩,hab,rfl⟩
  have hN2 : (N.erase z).card=2 := by
    rw [card_erase_of_mem hzN]
    change (cutNbrs G r).card-1=2
    rw [hr]
  have h := (card_le_card hsub).trans (odd_edgePairs_card_le_choose G (N.erase z))
  rw [←odd_triangleCount_eq_edgePairs,hN2] at h
  exact (by decide : ¬(2≤(2:ℕ).choose 2)) (hτ.trans h)

/-- In the actual residual, any effective degree-three high has three
high neighbors: split 2-lows give too many outside witnesses, and a
pendant neighbor prevents triangle rank at least two. -/
theorem odd_t31_h29_effective_degree_three_has_only_high_neighbors
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (d : OddMaxColoring G) (b : Bool) (hA : (highSide G d.1 b).card=15)
    {r : V} (hr : r∈oddEffectiveFragile G d.1 b) (hDeg : (cutNbrs G r).card=3) :
    cutNbrs G r⊆highVertices G := by
  obtain ⟨hrA,hr2⟩ := mem_filter.mp hr
  obtain ⟨hrH,hrC⟩ := highSide_mem.mp hrA
  obtain ⟨_,hMin,_⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨x,y,L,hL,_,hx,hy,hxs,hys,_,Lrow,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF d.1 d.2 b hA
  obtain ⟨⟨z,w,hZ,hCov⟩,_⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh d.1 b x y L hx hy hL hxs hys Lrow
  intro u hu
  rcases hCov u with huH|⟨i,rfl⟩|huz
  · exact huH
  · have huLow : L i∈lowTwo G := by
      rw [mem_lowTwo,Lrow]
      have hNe : x i≠y i := fun he=>Finset.disjoint_left.mp
        (highSides_disjoint G d.1 b) (hxs i) (he.symm ▸ hys i)
      simp [hNe]
    have hCross : d.1 (x i)≠d.1 (y i) := by
      rw [(highSide_mem.mp (hxs i)).2,(highSide_mem.mp (hys i)).2]
      cases b <;> decide
    have h3 := lowTwo_support_effective_outside_at_least_three G d.1 d.2 huLow hrH
      (Lrow i) hCross (mem_cutNbrs.mp hu).symm
    rw [hrC,hr2] at h3
    omega
  · have hzR : G.Adj z r := (huz ▸ mem_cutNbrs.mp hu).symm
    have hrw : r=w := mem_singleton.mp (hZ ▸ mem_cutNbrs.mpr hzR)
    exact (odd_p3_degree_three_high_avoids_pendant_support G hDeg (hMin _ hrH)
      (hrw.symm ▸ hZ)).elim

/-- The forced mixed terminal profile has its unique ordinary fragile
supported by two highs on the opposite side and one on its own side. -/
theorem odd_t31_h29_three_mobile_ordinary_terminal_high_split
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=3) :
    ∃ (d : OddMaxColoring G), (oddD4FlipGraph G).Reachable c d ∧
      ∃ b : Bool, (highSide G d.1 b).card=15 ∧ (oddD4Ties G d.1).card=1 ∧
        ∃ r∈oddEffectiveFragile G d.1 b, (cutNbrs G r).card=3 ∧
          (cutNbrs G r∩highSide G d.1 (!b)).card=2 ∧
          (cutNbrs G r∩highSide G d.1 b).card=1 := by
  obtain ⟨d,hDR,b,hA,hOne,r,hr,hD⟩ :=
    odd_t31_h29_three_mobile_one_d4_and_ordinary_terminal G hc hShape hn hh ht hF c hM
  have hN := odd_t31_h29_effective_degree_three_has_only_high_neighbors G hc hShape hn hh ht
    hF d b hA hr hD
  have hCut (v : V) (hv : v∈cutNbrs G r) :
      v∉highSide G d.1 b ↔ v∈highSide G d.1 (!b) := by
    constructor
    · intro h
      have hAll := (highSides_union G d.1 b).symm ▸ hN hv
      exact (mem_union.mp hAll).resolve_left h
    · intro h he
      exact Finset.disjoint_left.mp (highSides_disjoint G d.1 b) he h
  have hE : cutNbrs G r\highSide G d.1 b = cutNbrs G r∩highSide G d.1 (!b) := by
    ext v
    rw [mem_sdiff,mem_inter]
    exact ⟨fun h=>⟨h.1,(hCut _ h.1).mp h.2⟩,fun h=>⟨h.1,(hCut _ h.1).mpr h.2⟩⟩
  have hRow := (mem_filter.mp hr).2
  have hSum := card_sdiff_add_card_inter (cutNbrs G r) (highSide G d.1 b)
  rw [hRow,hD] at hSum
  exact ⟨d,hDR,b,hA,hOne,r,hr,hD,by rw [←hE,hRow],by omega⟩

#print axioms odd_t31_h29_effective_degree_three_has_only_high_neighbors
#print axioms odd_t31_h29_three_mobile_ordinary_terminal_high_split
end Wowii384b.Kernel
