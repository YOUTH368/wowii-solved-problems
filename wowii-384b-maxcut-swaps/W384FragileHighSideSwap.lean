/- SPDX-License-Identifier: MIT -/
import Anchor41

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

def fragileFlip (c : V → Bool) (u : V) := Function.update c u (!c u)

theorem fragileFlip_score (G : SimpleGraph V) (c : V → Bool) (u : V) :
    (cutScore G (fragileFlip c u) : ℤ) - cutScore G c =
      2 * ((cutNbrs G u).card - 2 * (rowCost G c u : ℤ)) := by
  classical
  have hr := flip_row_sum G c u
  change rowCost G c u + rowCost G (fragileFlip c u) u = _ at hr
  have hbase :
      (∑ a ∈ (univ : Finset V).erase u, ∑ b ∈ (univ : Finset V).erase u,
        crossCost G (fragileFlip c u) a b) =
      ∑ a ∈ (univ : Finset V).erase u, ∑ b ∈ (univ : Finset V).erase u, crossCost G c a b := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp [crossCost,fragileFlip,Function.update_of_ne (mem_erase.mp ha).1,
      Function.update_of_ne (mem_erase.mp hb).1]
  rw [cutScore_split G c u,cutScore_split G (fragileFlip c u) u,hbase]
  omega

theorem fragileFlip_cross_row (G : SimpleGraph V) (c : V → Bool) {u v : V}
    (huv : G.Adj u v) (hc : c u ≠ c v) :
    rowCost G c v = rowCost G (fragileFlip c u) v + 1 := by
  classical
  have h1 := sum_erase_add (univ : Finset V) (crossCost G c v) (mem_univ u)
  have h2 := sum_erase_add (univ : Finset V) (crossCost G (fragileFlip c u) v) (mem_univ u)
  change _ = rowCost G c v at h1
  change _ = rowCost G (fragileFlip c u) v at h2
  have hu1 : crossCost G c v u = 1 := by simp [crossCost,huv.symm,Ne.symm hc]
  have hu2 : crossCost G (fragileFlip c u) v u = 0 := by
    have he : c v = !c u := by cases hU : c u <;> cases hV : c v <;> simp_all
    simp [crossCost,fragileFlip,Function.update_of_ne huv.ne.symm,he]
  have hbase : (∑ a ∈ (univ : Finset V).erase u, crossCost G c v a) =
      ∑ a ∈ (univ : Finset V).erase u, crossCost G (fragileFlip c u) v a := by
    apply sum_congr rfl
    intro a ha
    simp [crossCost,fragileFlip,Function.update_of_ne huv.ne.symm,
      Function.update_of_ne (mem_erase.mp ha).1]
  omega

theorem fragile_pair_margin_or_swap (G : SimpleGraph V) (c : V → Bool) {u v : V}
    (hMax : ∀ d,cutScore G d ≤ cutScore G c)
    (huv : G.Adj u v) (hc : c u ≠ c v)
    (hu : 2 * rowCost G c u = (cutNbrs G u).card + 1) :
    (cutNbrs G v).card+1 ≤ 2 * rowCost G c v ∧
    (2 * rowCost G c v = (cutNbrs G v).card+1 →
      cutScore G (fragileFlip (fragileFlip c u) v) = cutScore G c) := by
  have hr := fragileFlip_cross_row G c huv hc
  have hp := fragileFlip_score G c u
  have hq := fragileFlip_score G (fragileFlip c u) v
  have hm := hMax (fragileFlip (fragileFlip c u) v)
  constructor <;> omega

#print axioms fragile_pair_margin_or_swap

theorem fragileFlip_noedge_row (G : SimpleGraph V) (c : V → Bool) {u v : V}
    (hne : u ≠ v) (hNo : ¬G.Adj u v) :
    rowCost G (fragileFlip c u) v = rowCost G c v := by
  classical
  apply sum_congr rfl
  intro a _
  by_cases h : a=u
  · subst a
    have hNV : ¬G.Adj v u := fun hh=>hNo hh.symm
    simp [crossCost,hNV]
  · simp [crossCost,fragileFlip,Function.update_of_ne hne.symm,Function.update_of_ne h]

theorem fragile_nonadj_support_margin_sum (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ d,cutScore G d ≤ cutScore G c) {b x y : V}
    (hbx : G.Adj b x) (hby : G.Adj b y) (hxy : x ≠ y) (hNo : ¬G.Adj x y)
    (hx : c b ≠ c x) (hy : c b ≠ c y)
    (hb : 2 * rowCost G c b = (cutNbrs G b).card + 1) :
    (cutNbrs G x).card+(cutNbrs G y).card+3 ≤ 2 * rowCost G c x + 2 * rowCost G c y := by
  let f := fragileFlip c b
  let g := fragileFlip f x
  have hxF : rowCost G c x = rowCost G f x + 1 := fragileFlip_cross_row G c hbx hx
  have hyF : rowCost G c y = rowCost G f y + 1 := fragileFlip_cross_row G c hby hy
  have hyG : rowCost G g y = rowCost G f y := fragileFlip_noedge_row G f hxy hNo
  have h1 := fragileFlip_score G c b
  have h2 := fragileFlip_score G f x
  have h3 := fragileFlip_score G g y
  have hmax := hMax (fragileFlip g y)
  change (cutScore G f : ℤ) - cutScore G c =
      2 * ((cutNbrs G b).card - 2 * (rowCost G c b : ℤ)) at h1
  change (cutScore G g : ℤ) - cutScore G f =
      2 * ((cutNbrs G x).card - 2 * (rowCost G f x : ℤ)) at h2
  omega

#print axioms fragile_nonadj_support_margin_sum
theorem fragile_high_side_swap_keeps_ordinary
    (G : SimpleGraph V) (c : V → Bool) (q : Bool)
    (hMax : ∀ d,cutScore G d ≤ cutScore G c) {b d x y : V}
    (hb : b ∈ highSide G c (!q)) (hd : d ∈ highSide G c (!q))
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c q)
    (hdx : d ≠ x) (hdy : d ≠ y) (hxy : x ≠ y)
    (hN : cutNbrs G b = {d,x,y})
    (hMargin : 2 * rowCost G c x = (cutNbrs G x).card+1) :
    ∃ f, (∀ g,cutScore G g ≤ cutScore G f) ∧
      (highSide G f q).card = (highSide G c q).card ∧
      b ∈ highSide G f q ∧ (cutNbrs G b).card=3 ∧
      (cutNbrs G b \ highSide G f q).card=2 := by
  let f := fragileFlip (fragileFlip c b) x
  have hb0 := mem_filter.mp hb
  have hd0 := mem_filter.mp hd
  have hx0 := mem_filter.mp hx
  have hy0 := mem_filter.mp hy
  have hbxA : G.Adj b x := mem_cutNbrs.mp (by simp [hN])
  have hbdA : G.Adj b d := mem_cutNbrs.mp (by simp [hN])
  have hbyA : G.Adj b y := mem_cutNbrs.mp (by simp [hN])
  have hOpp : c b ≠ c x := by rw [hb0.2,hx0.2]; cases q <;> decide
  have hOppY : c b ≠ c y := by rw [hb0.2,hy0.2]; cases q <;> decide
  have hSame : c b = c d := hb0.2.trans hd0.2.symm
  have hneD : d ≠ b := hbdA.ne.symm
  have hneX : x ≠ b := hbxA.ne.symm
  have hneY : y ≠ b := hbyA.ne.symm
  have hN3 : (cutNbrs G b).card = 3 := by
    rw [hN,card_insert_of_notMem (by simp [hdx,hdy]),card_pair hxy]
  have hR2 : (crossNbrs G c b).card = 2 := by
    suffices he : crossNbrs G c b = {x,y} by rw [he,card_pair hxy]
    ext a
    have ha : G.Adj b a ↔ a=d ∨ a=x ∨ a=y := by
      rw [←mem_cutNbrs,hN]
      simp
    rw [mem_crossNbrs,ha]
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,hh⟩
      exact h.elim (fun e=>False.elim (hh (e ▸ hSame))) id
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl),hOpp⟩
      · exact ⟨Or.inr (Or.inr rfl),hOppY⟩
  have hMb : 2 * rowCost G c b = (cutNbrs G b).card+1 := by
    rw [rowCost_eq_card,hR2,hN3]
  have hScore := (fragile_pair_margin_or_swap G c hMax hbxA hOpp hMb).2 hMargin
  change cutScore G f = cutScore G c at hScore
  have hbF : f b = q := by
    simp [f,fragileFlip,Function.update_of_ne hneX.symm,hb0.2]
  have hxF : f x = !q := by
    simp [f,fragileFlip,Function.update_of_ne hneX,hx0.2]
  have hRest {a} (haB : a ≠ b) (haX : a ≠ x) : f a = c a := by
    simp [f,fragileFlip,Function.update_of_ne haB,Function.update_of_ne haX]
  have hBN : b ∉ highSide G c q := by
    intro hn
    exact hOpp ((mem_filter.mp hn).2.trans hx0.2.symm)
  have hs : highSide G f q = insert b ((highSide G c q).erase x) := by
    ext a
    by_cases hab : a=b
    · subst a
      simp [highSide,hbF,hb0.1]
    · by_cases hax : a=x
      · subst a
        simp [highSide,hxF,hneX]
      · simp [highSide,hRest hab hax,hab,hax]
  have hSize : (highSide G f q).card = (highSide G c q).card := by
    rw [hs,card_insert_of_notMem (fun h=>hBN (mem_of_mem_erase h)),card_erase_of_mem hx]
    have hp : 0 < (highSide G c q).card := card_pos.mpr ⟨x,hx⟩
    omega
  have hDif : cutNbrs G b \ highSide G f q = {d,x} := by
    have hdN : d ∉ highSide G f q := by
      intro h
      have hc := (mem_filter.mp h).2
      rw [hRest hneD hdx,hd0.2] at hc
      cases q <;> contradiction
    have hxN : x ∉ highSide G f q := by
      intro h
      have hc := (mem_filter.mp h).2
      rw [hxF] at hc
      cases q <;> contradiction
    have hyM : y ∈ highSide G f q := by
      exact mem_filter.mpr ⟨hy0.1,(hRest hneY hxy.symm).trans hy0.2⟩
    ext a
    simp only [mem_sdiff,hN,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,hh⟩
      exact h.elim Or.inl (fun he=>he.elim Or.inr (fun e=>False.elim (hh (e ▸ hyM))))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl,hdN⟩
      · exact ⟨Or.inr (Or.inl rfl),hxN⟩
  exact ⟨f,fun g=>hScore.symm ▸ hMax g,hSize,mem_filter.mpr ⟨hb0.1,hbF⟩,hN3,by rw [hDif,card_pair hdx]⟩

#print axioms fragile_high_side_swap_keeps_ordinary
end Wowii384b.Kernel
