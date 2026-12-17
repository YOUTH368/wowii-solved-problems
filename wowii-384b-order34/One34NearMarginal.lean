import One34NearSetup

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace One34NearSetup
variable {G : SimpleGraph V} {r : One34Data G} {j : Fin 9} (a : One34NearSetup G r j)

theorem d_bounds (w : V) (hw : w∈a.P) :
    3≤a.dNom w ∧ a.dNom w≤10 ∧ a.dNom w≤(cutNbrs G w).card := by
  have hh := (mem_sdiff.mp hw).1
  unfold dNom idx
  rw [dif_pos (show w∈highVertices G from hh)]
  have h := one34_near_bounds a.m (r.e.symm ⟨w,hh⟩)
  exact ⟨h.1,h.2.1,by simpa only [Equiv.apply_symm_apply] using a.hDegree (r.e.symm ⟨w,hh⟩)⟩

theorem eff_bound (w : V) (hw : w∈a.P) :
    near36Effective j (a.dNom w) (a.status w)≤(a.available w).card := by
  have hd := (a.d_bounds w hw).2.2
  by_cases j0 : j=0
  · have hst : a.status w=0 := by simp [status,B,J,j0]
    simpa [near36Effective,available,j0,hst] using hd
  by_cases hB : w∈capBadVertices G a.q.c
  · have hBw : w∈a.B := by simpa [B,j0] using And.intro hB hw
    have hS := (a.status2 w).mpr hBw
    have hc : a.q.c∈cutNbrs G w :=
      mem_cutNbrs.mpr (mem_cutNbrs.mp ((capBadVertices_subset G a.q.c hB))).symm
    have hGeom := capNeighbor_degree G a.q.c w (capBadVertices_subset G a.q.c hB)
    rw [a.q.degree j0] at hGeom
    have hD : nearPickD j-near36Defect j≤(cutNbrs G w).card :=
      (Nat.sub_le_sub_left (a.q.defect j0) _).trans hGeom
    rw [available,if_pos ⟨j0,hB⟩,card_erase_of_mem hc,near36Effective,hS]
    have hf : (2 : Fin 3)≠1 := by decide
    simp only [hf,if_false,if_true]
    exact Nat.sub_le_sub_right (max_le hD hd) _
  · rw [available,if_neg (fun h => hB h.2)]
    by_cases hJ : w∈a.J
    · have hS := (a.status1 w).mpr hJ
      rw [J,if_neg j0] at hJ
      have hD := capGoodNeighbor_degree G a.q.c w (mem_sdiff.mp hJ).1 (mem_sdiff.mp hJ).2
      rw [a.q.degree j0] at hD
      simpa only [near36Effective,hS,if_true] using (max_le hD hd)
    · have hB' : w∉a.B := by simp [B,j0,hB]
      have hS : a.status w=0 := by simp [status,hJ,hB']
      simpa [near36Effective,hS] using hd

theorem good_fixed (w : V) (h : a.status w=1) : a.q.c∈a.available w ∧ a.q.c∉a.P := by
  have hJ := (a.status1 w).mp h
  have h0 : j≠0 := by intro h0; simp [J,h0] at hJ
  rw [J,if_neg h0] at hJ
  rw [available,if_neg (fun h => (mem_sdiff.mp hJ).2 h.2)]
  exact ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_sdiff.mp hJ).1).symm,
    fun h => (mem_sdiff.mp h).2 (by simp [C,h0])⟩

theorem leaf_fixed (w : V) (h : w∈a.E) : a.z∈a.available w ∧ a.z∉a.P := by
  have he : w=(r.e 0).val := mem_singleton.mp h
  have hc : a.z≠a.q.c := fun he => a.hz (he ▸ a.q.high)
  have hn : a.z∈cutNbrs G w := he.symm ▸ a.hzNbr
  refine ⟨?_,fun hq => a.hz (mem_sdiff.mp hq).1⟩
  unfold available
  split
  · exact mem_erase.mpr ⟨hc,hn⟩
  · exact hn

theorem local_score (hh : (highVertices G).card=34) (k : ℕ) (w : V) (hw : w∈a.P∪a.C) :
    a.score k w≤((a.P.powersetCard k).filter
      (fun K => w∈alwaysOmit (cutNbrs G) ∅ a.C K)).card := by
  classical
  let N := cutNbrs G
  have hp := a.P_card hh
  rcases mem_union.mp hw with hP | hC
  · have hd := a.d_bounds w hP
    have hPbig : 32≤near36P true j := by
      by_cases h0 : j=0 <;> simp [near36P,near36H,h0]
    have hEff := near36_role_bounds j ⟨a.dNom w-3,by omega⟩ (a.status w)
    change 2≤near36Effective j (a.dNom w-3+3) (a.status w) ∧
      near36Effective j (a.dNom w-3+3) (a.status w)≤10 at hEff
    rw [show a.dNom w-3+3=a.dNom w by omega] at hEff
    have hMarg := one_center_local_roles a.P a.C ∅ N a.available
      w a.q.c a.z k (near36Effective j (a.dNom w) (a.status w))
      (decide (a.status w=1)) (decide (w∈a.E)) hP a.PC a.available_sub a.available_link
      (fun h => G.irrefl (mem_cutNbrs.mp (a.available_sub _ h))) (by omega)
      (a.eff_bound w hP) (by omega)
      (fun h => a.good_fixed w (of_decide_eq_true h)) (fun h => a.leaf_fixed w (of_decide_eq_true h))
      (fun h => a.hz (h ▸ a.q.high))
    rw [hp] at hMarg
    rw [score,if_pos hP,near36Role]
    by_cases h1 : a.status w=1 <;> by_cases h2 : w∈a.E <;> simpa [h1,h2] using hMarg
  · have h0 : j≠0 := fun h => by simp [C,h] at hC
    have he : w=a.q.c := by simpa [C,h0] using hC
    subst w
    have hP : a.q.c∉a.P := fun h => (Finset.disjoint_left.mp a.PC) h hC
    have hD := a.q.degree h0
    have hhbig : 32≤near36P true j := by
      by_cases h0 : j=0 <;> simp [near36P,near36H,h0]
    have hD9 : nearPickD j≤9 := by
      have h := j.isLt
      unfold nearPickD
      by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> simp [h0,h1]
    have hM := alwaysSingleCenter_lower a.P ∅ N a.q.c k
      (fun h => G.irrefl (mem_cutNbrs.mp h)) (by change (cutNbrs G a.q.c).card<a.P.card; omega)
    change alwaysCenterNumerator a.P.card (cutNbrs G a.q.c).card k ≤ _ at hM
    rw [hp,hD] at hM
    rw [score,if_neg hP,if_pos hC]
    simpa only [C,if_neg h0] using hM
#print axioms local_score
end One34NearSetup
end Wowii384b.Kernel
