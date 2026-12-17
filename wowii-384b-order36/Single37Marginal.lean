import Single37Setup

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Single37Setup
variable {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9} (a : Single37Setup G r j)

theorem d_bounds (w : V) (hw : w∈a.P) :
    3≤a.dNom w ∧ a.dNom w≤10 ∧ a.dNom w≤(cutNbrs G w).card := by
  have hh := (mem_sdiff.mp hw).1
  unfold dNom idx
  rw [dif_pos (show w∈highVertices G from hh)]
  have h := nearFullDegree_bounds r.upper r.near (r.e.symm ⟨w,hh⟩)
  exact ⟨h.1,h.2,by simpa only [Equiv.apply_symm_apply] using r.degree (r.e.symm ⟨w,hh⟩)⟩

theorem eff_bound (w : V) (hw : w∈a.P) :
    single37Effective j (a.dNom w) (a.status w)≤(a.available w).card := by
  have hd := (a.d_bounds w hw).2.2
  by_cases j0 : j=0
  · have hst : a.status w=0 := by simp [status,B,J,j0]
    simpa [single37Effective,available,j0,hst] using hd
  by_cases hB : w∈a.q.B
  · have hBw : w∈a.B := by simpa [B,j0] using And.intro hB hw
    have hS := (a.status2 w).mpr hBw
    have hc : a.q.c∈cutNbrs G w :=
      mem_cutNbrs.mpr (mem_cutNbrs.mp (a.q.hBadSub hB)).symm
    have hD := a.q.bad_degree j0 hB
    rw [a.q.hDegree j0] at hD
    rw [available,if_pos ⟨j0,hB⟩,card_erase_of_mem hc,single37Effective,hS]
    have hf : (2 : Fin 3)≠1 := by decide
    simp only [hf,if_false,if_true]
    exact Nat.sub_le_sub_right (max_le hD hd) _
  · rw [available,if_neg (fun h => hB h.2)]
    by_cases hJ : w∈a.J
    · have hS := (a.status1 w).mpr hJ
      rw [J,if_neg j0] at hJ
      have hD := (a.q.good_bounds j0 hJ).1
      rw [a.q.hDegree j0] at hD
      simpa only [single37Effective,hS,if_true] using (max_le hD hd)
    · have hB' : w∉a.B := by simp [B,j0,hB]
      have hS : a.status w=0 := by simp [status,hJ,hB']
      simpa [single37Effective,hS] using hd

theorem good_fixed (w : V) (h : a.status w=1) : a.q.c∈a.available w ∧ a.q.c∉a.P := by
  have hJ := (a.status1 w).mp h
  have h0 : j≠0 := by intro h0; simp [J,h0] at hJ
  rw [J,if_neg h0] at hJ
  rw [available,if_neg (fun h => (mem_sdiff.mp hJ).2 h.2)]
  exact ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_sdiff.mp hJ).1).symm,
    fun h => (mem_sdiff.mp h).2 (by simp [C,h0])⟩

theorem leaf_fixed (w : V) (h : w∈a.E) : a.z∈a.available w ∧ a.z∉a.P := by
  have he : w=a.ell := by
    cases hW : nearPickWeak j
    · simpa [E,hW] using h
    · simp [E,hW] at h
  have hc : a.z≠a.q.c := fun he => a.hz (he ▸ a.q.hHigh)
  have hn : a.z∈cutNbrs G w := by
    subst w
    exact mem_cutNbrs.mpr (mem_cutNbrs.mp (a.hzNbr.symm ▸ mem_singleton_self _)).symm
  refine ⟨?_,fun hq => a.hz (mem_sdiff.mp hq).1⟩
  unfold available
  split
  · exact mem_erase.mpr ⟨hc,hn⟩
  · exact hn

theorem low_no_center (w : V) (hw : w∈a.L) : Disjoint (cutNbrs G w) a.C := by
  cases hW : nearPickWeak j
  · have he : w=a.x := by simpa [L,hW] using hw
    by_cases h0 : j=0
    · simp [C,h0]
    · rw [C,if_neg h0]
      apply Finset.disjoint_left.mpr
      intro c hc hq
      have h' : c=a.q.c := mem_singleton.mp hq
      subst c
      exact a.hx (a.q.nonweak_neighbors_high h0 hW (he ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp hc).symm))
  · simp [L,hW] at hw

theorem local_score (hh : (highVertices G).card=35) (w : V) (hw : w∈a.P∪a.C∪a.L) :
    a.score w≤((a.P.powersetCard 21).filter
      (fun K => w∈alwaysOmit (cutNbrs G) a.L a.C K)).card := by
  classical
  let N := cutNbrs G
  have hp := a.P_card hh
  rcases mem_union.mp hw with hs | hL
  · rcases mem_union.mp hs with hP | hC
    · have hd := a.d_bounds w hP
      have hprof := single37_profile_bounds j
      have hEff := hprof.2.2 ⟨a.dNom w-3,by omega⟩ (a.status w)
      change 2≤single37Effective j (a.dNom w-3+3) (a.status w) ∧
        single37Effective j (a.dNom w-3+3) (a.status w)≤10 at hEff
      rw [show a.dNom w-3+3=a.dNom w by omega] at hEff
      have hMarg := one_center_local_roles a.P a.C a.L N a.available
        w a.q.c a.z 21 (single37Effective j (a.dNom w) (a.status w))
        (decide (a.status w=1)) (decide (w∈a.E)) hP a.PC a.available_sub a.available_link
        (fun h => G.irrefl (mem_cutNbrs.mp (a.available_sub _ h))) (by omega)
        (a.eff_bound w hP) (by omega)
        (fun h => a.good_fixed w (of_decide_eq_true h)) (fun h => a.leaf_fixed w (of_decide_eq_true h))
        (fun h => a.hz (h ▸ a.q.hHigh))
      rw [hp] at hMarg
      rw [score,if_pos hP,single37Role]
      by_cases h1 : a.status w=1 <;> by_cases h2 : w∈a.E <;> simpa [h1,h2] using hMarg
    · have h0 : j≠0 := fun h => by simp [C,h] at hC
      have he : w=a.q.c := by simpa [C,h0] using hC
      subst w
      have hP : a.q.c∉a.P := fun h => (Finset.disjoint_left.mp a.PC) h hC
      have hD := a.q.hDegree h0
      have hhbig := single37_profile_bounds j
      have hM := alwaysSingleCenter_lower a.P a.L N a.q.c 21
        (fun h => G.irrefl (mem_cutNbrs.mp h)) (by change (cutNbrs G a.q.c).card<a.P.card; omega)
      change alwaysCenterNumerator a.P.card (cutNbrs G a.q.c).card 21 ≤ _ at hM
      rw [hp,hD] at hM
      rw [score,if_neg hP,if_pos hC]
      simpa only [C,if_neg h0] using hM
  · have hW : nearPickWeak j=false := by
      cases h : nearPickWeak j
      · rfl
      · simp [L,h] at hL
    have hEq : w=a.x := by simpa [L,hW] using hL
    subst w
    have hxP : a.x∉a.P := fun h => a.hx (mem_sdiff.mp h).1
    have hxC : a.x∉a.C := fun h => a.hx (a.C_sub h)
    have hN : (a.P∩N a.x).card≤2 := (card_le_card inter_subset_right).trans a.hx2.le
    have hLow := low_nominal_lower a.P a.L N a.x 21 2 hL a.hx2.ge hN
    rw [hp] at hLow
    have hTransfer : ((a.P.powersetCard 21).filter (fun K => a.x∈augmentOmit N a.L K)).card ≤
        ((a.P.powersetCard 21).filter (fun K => a.x∈alwaysOmit N a.L a.C K)).card := by
      apply card_le_card
      intro K hK
      obtain ⟨hK,hxO⟩ := mem_filter.mp hK
      have hNotK : a.x∉K := fun h => hxP ((mem_powersetCard.mp hK).1 h)
      have hxLow : a.x∈omitLow N a.L K :=
        (mem_union.mp hxO).resolve_left (fun h => hNotK (omitMarked_subset _ _ h))
      obtain ⟨hxL,hd,hD2⟩ := mem_filter.mp hxLow
      have hxLow' : a.x∈omitLow N a.L (K∪a.C) :=
        mem_filter.mpr ⟨hxL,Finset.disjoint_union_right.mpr ⟨hd,a.low_no_center a.x hL⟩,hD2⟩
      exact mem_filter.mpr ⟨hK,augment_subset_withCapOmissions N a.L a.C (K∪a.C) (mem_union_right _ hxLow')⟩
    rw [score,if_neg hxP,if_neg hxC]
    exact hLow.trans hTransfer

#print axioms local_score
end Single37Setup
end Wowii384b.Kernel
