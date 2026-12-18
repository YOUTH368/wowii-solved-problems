/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three distinct mobile ranks occupy three of 2,3,4,5; two distinct
ordinary degree-three highs would occupy both 2 and 3, leaving too few. -/
theorem odd_p3_three_degree_four_sites_at_most_one_ordinary
    (G : SimpleGraph V) (M : Finset V) (hM : M.card=3)
    (hMH : M⊆highVertices G)
    (hM4 : ∀ v∈M, (cutNbrs G v).card=4) (hM5 : ∀ v∈M, triangleCount G v≤5)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ v∈highVertices G, 2≤triangleCount G v) :
    ((highVertices G).filter (fun v=>(cutNbrs G v).card=3)).card≤1 := by
  classical
  let E := (highVertices G).filter (fun v=>(cutNbrs G v).card=3)
  let IE := E.image (triangleCount G)
  let IM := M.image (triangleCount G)
  have hIC : IE.card=E.card := card_image_of_injOn (hInj.mono
    (fun _ h=>(mem_filter.mp h).1))
  have hIM : IM.card=3 := (card_image_of_injOn (hInj.mono hMH)).trans hM
  have hIE : IE⊆Finset.Icc 2 3 := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    obtain ⟨hvH,hvD⟩ := mem_filter.mp hv
    have hUp := triangleCount_le_choose_cutNbrs G v
    rw [hvD] at hUp
    exact mem_Icc.mpr ⟨hMin v hvH,hUp.trans (by decide)⟩
  change E.card≤1
  by_contra hBad
  have hIS : IE=Finset.Icc 2 3 := eq_of_subset_of_card_le hIE (by
    have hc : (Finset.Icc 2 3).card=2 := by decide
    omega)
  have hMS : IM⊆Finset.Icc 4 5 := by
    intro k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    refine mem_Icc.mpr ⟨?_,hM5 _ hv⟩
    by_contra! hLow
    have hIn : triangleCount G v ∈ IE :=
      hIS.symm ▸ mem_Icc.mpr ⟨hMin _ (hMH hv),by omega⟩
    obtain ⟨w,hw,he⟩ := mem_image.mp hIn
    obtain ⟨hwH,hwD⟩ := mem_filter.mp hw
    have hwv := hInj hwH (hMH hv) he
    rw [hwv,hM4 _ hv] at hwD
    contradiction
  have hSmall := card_le_card hMS
  have h45 : (Finset.Icc 4 5).card=2 := by decide
  omega

/-- A genuine three-mobile component forces a unique degree-three high
in the actual graph, and that high appears as an effective fragile. -/
theorem odd_t31_h29_three_mobile_unique_ordinary
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=3) :
    ∃! v, v∈highVertices G ∧ (cutNbrs G v).card=3 := by
  obtain ⟨d,_,q,_,v,hv,h3⟩ :=
    odd_t31_h29_three_mobile_reachable_ordinary_fragile G hc hShape hn hh ht hF c hM
  have hHv := (highSide_mem.mp (mem_filter.mp hv).1).1
  have hM4 (w : V) (hw : w∈oddD4Mobile G c) : (cutNbrs G w).card=4 := by
    obtain ⟨e,_,he⟩ := mem_oddD4Mobile.mp hw
    exact (mem_oddD4Ties.mp he).1
  have hMH : oddD4Mobile G c⊆highVertices G :=
    fun w hw=>mem_highVertices.mpr (by rw [hM4 w hw]; decide)
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hM5 (w : V) (hw : w∈oddD4Mobile G c) : triangleCount G w≤5 := by
    rcases oddD4_mobile_has_companion_or_card_le_one G c hw with ⟨e,hER,u,hu,hwT,hne⟩|hSmall
    · have huM := mem_oddD4Mobile.mpr ⟨e,hER,hu⟩
      have ha := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF e hwT hu hne.symm
      exact odd_p4_degree_four_adj_triangle_ne_le_five G ha (hM4 _ hw) (hM4 _ huM)
        (fun he=>ha.ne (hInj (hMH hw) (hMH huM) he))
    · omega
  have hOne := odd_p3_three_degree_four_sites_at_most_one_ordinary G _ hM hMH hM4 hM5 hInj hMin
  refine ⟨v,⟨hHv,h3⟩,?_⟩
  intro w hw
  by_contra hn
  have hTwo : 1 < ((highVertices G).filter (fun v=>(cutNbrs G v).card=3)).card :=
    one_lt_card.mpr ⟨w,mem_filter.mpr hw,v,mem_filter.mpr ⟨hHv,h3⟩,hn⟩
  omega

#print axioms odd_p3_three_degree_four_sites_at_most_one_ordinary
#print axioms odd_t31_h29_three_mobile_unique_ordinary
end Wowii384b.Kernel
