/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No actual failing (33,31,29) canonical component can have three
mobile vertices. The established universal four-site cap and exclusion
of four thus leave at most two mobile sites. -/
theorem odd_t31_h29_three_mobile_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (htCount : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hMc : (oddD4Mobile G c).card=3) : False := by
  classical
  obtain ⟨d,hR,q,hLarge,hOne,r,hr,hr3⟩ :=
    odd_t31_h29_three_mobile_one_d4_and_ordinary_terminal G hc hShape hn hh htCount hF c hMc
  obtain ⟨b,t,x,y,htx,hty,hxy,hxt,hyt,hnxy,hM,⟨D⟩⟩ :=
    odd_t31_h29_three_mobile_exact_path_frame G hc hShape hn hh htCount hF c hMc
  have hc0 : (oddD4State G c D.d0 b).card=1 := by rw [D.s0,card_singleton]
  have hc1 : (oddD4State G c D.d1 b).card=2 := by rw [D.s1,card_pair htx]
  have hc2 : (oddD4State G c D.d2 b).card=1 := by rw [D.s2,card_singleton]
  have hc3 : (oddD4State G c D.d3 b).card=2 := by rw [D.s3,card_pair hxy]
  have h01 : D.d0≠D.d1 := by
    intro he
    rw [he,hc1] at hc0
    contradiction
  have h02 : D.d0≠D.d2 := by
    intro he
    have hh' := D.s0
    rw [he,D.s2] at hh'
    exact htx (mem_singleton.mp (hh'.symm ▸ mem_singleton_self t))
  have h03 : D.d0≠D.d3 := by
    intro he
    rw [he,hc3] at hc0
    contradiction
  have h12 : D.d1≠D.d2 := by
    intro he
    rw [he,hc2] at hc1
    contradiction
  have h13 : D.d1≠D.d3 := by
    intro he
    have hh' := D.s1
    rw [he,D.s3] at hh'
    have h : t∈({x,y}:Finset V) := hh'.symm ▸ mem_insert_self _ _
    exact ((by simpa only [mem_insert,mem_singleton] using h):t=x∨t=y).elim htx hty
  have h23 : D.d2≠D.d3 := by
    intro he
    rw [he,hc3] at hc2
    contradiction
  have hd : d=D.d0 ∨ d=D.d1 ∨ d=D.d2 ∨ d=D.d3 := by
    by_contra! h
    obtain ⟨h0,h1,h2,h3⟩ := h
    let f : Fin 5 → OddMaxColoring G := ![D.d0,D.d1,D.d2,D.d3,d]
    have hf : Function.Injective f := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hFR (i : Fin 5) : (oddD4FlipGraph G).Reachable c (f i) := by
      fin_cases i <;> first | exact D.r0 | exact D.r1 | exact D.r2 | exact D.r3 | exact hR
    exact odd_t31_h29_d4_no_five_reachable_cuts G hc hShape hn hh htCount hF c ⟨f,hf⟩ hFR
  have hOpp0 : oddD4State G c D.d0 (!b)={x,y} := by
    rw [oddD4State_compl,D.s0,hM,odd_p3_sdiff_singleton_triple htx hty]
  have hOpp1 : oddD4State G c D.d1 (!b)={y} := by
    rw [oddD4State_compl,D.s1,hM,odd_p3_sdiff_pair_triple hty hxy]
  have hOpp2 : oddD4State G c D.d2 (!b)={t,y} := by
    rw [oddD4State_compl,D.s2,hM,insert_comm t x {y},odd_p3_sdiff_singleton_triple htx.symm hxy]
  have hOpp3 : oddD4State G c D.d3 (!b)={t} := by
    rw [oddD4State_compl,D.s3,hM,insert_comm t x {y},pair_comm t y,odd_p3_sdiff_pair_triple htx.symm hty.symm]
  have hP : (highSide G c.1 b\oddD4Mobile G c).card=13 :=
    oddD4_fixed_color_card_thirteen G c D.d0 D.d1 b hF hh htCount D.r0 D.r1 hc0 hc1
  have hQ : (highSide G c.1 (!b)\oddD4Mobile G c).card=13 :=
    oddD4_fixed_color_card_thirteen G c D.d1 D.d0 (!b) hF hh htCount D.r1 D.r0
      (by rw [hOpp1,card_singleton]) (by rw [hOpp0,card_pair hxy])
  have hL0 : (highSide G D.d0.1 (!b)).card=15 := by
    have h := oddD4State_card_add_fixed G c D.d0 (!b) D.r0
    rw [hOpp0,card_pair hxy,hQ] at h
    exact h.symm
  have hL3 : (highSide G D.d3.1 b).card=15 := by
    have h := oddD4State_card_add_fixed G c D.d3 b D.r3
    rw [hc3,hP] at h
    exact h.symm
  have honeColor (e : OddMaxColoring G) (q q' : Bool) (h1 : (highSide G e.1 q).card=15)
      (h2 : (highSide G e.1 q').card=15) : q=q' := by
    by_contra hne
    have he : q'=(!q) := by cases q <;> cases q' <;> simp_all
    have hSum := highSide_card_add G e.1 q
    rw [←he,h1,h2,hh] at hSum
    contradiction
  rcases hd with h|h|h|h
  · subst d
    have hq := honeColor D.d0 q (!b) hLarge hL0
    subst q
    let D' : OddP3StateProjection G c (!b) t y x :=
      ⟨D.d3,D.d2,D.d1,D.d0,D.r3,D.r2,D.r1,D.r0,hOpp3,hOpp2,hOpp1,
        hOpp0.trans (pair_comm _ _),D.a3,D.a2,D.a1,D.a0⟩
    have hM' : oddD4Mobile G c={t,y,x} := hM.trans (by rw [pair_comm x y])
    exact odd_t31_h29_actual_three_mobile_forbidden_terminal G hc hShape hn hh
      htCount hF c hMc (!b) t y x r hty htx hxy.symm hyt hxt (fun he=>hnxy he.symm)
      hM' D' hr hr3
  · subst d
    rw [D.a1,card_pair htx] at hOne
    contradiction
  · subst d
    rw [D.a2,card_pair hty] at hOne
    contradiction
  · subst d
    have hq := honeColor D.d3 q b hLarge hL3
    subst q
    exact odd_t31_h29_actual_three_mobile_forbidden_terminal G hc hShape hn hh
      htCount hF c hMc b t x y r htx hty hxy hxt hyt hnxy hM D hr hr3

/-- Improved universal mobile-site bound in the actual residual. -/
theorem odd_t31_h29_d4_mobile_card_le_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G) :
    (oddD4Mobile G c).card≤2 := by
  have h3 := odd_t31_h29_d4_mobile_card_le_three G hc hShape hn hh ht hF c
  by_contra he
  exact odd_t31_h29_three_mobile_impossible G hc hShape hn hh ht hF c (by omega)

#print axioms odd_t31_h29_three_mobile_impossible
#print axioms odd_t31_h29_d4_mobile_card_le_two
end Wowii384b.Kernel
