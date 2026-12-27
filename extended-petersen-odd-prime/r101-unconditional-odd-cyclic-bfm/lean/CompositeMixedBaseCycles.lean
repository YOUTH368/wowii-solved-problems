/- SPDX-License-Identifier: MIT -/
import CompositeColoredOneRow
import CompositeUnitNecessary

namespace CompositeMixedBaseCycles
open Finset EPGOrbit EPGGeneral CompositeColoredGrid CompositeColoredOneRow
open CompositeTwistBase CompositeTwistBaseCover CompositeOddUniversalOneUnit

theorem single_direction_cycle_unit {m : ℕ} [NeZero m] (a : ZMod m)
    (C : ZMod m→ZMod m) (hc : Function.Bijective C)
    (hC : baseCycleCover C⊆edgeOrbit a) : IsUnit a := by
  by_contra hnu
  have hnc : ¬m.Coprime a.val := by
    intro h
    apply hnu
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val m).mpr h.symm
  obtain ⟨p,hp,hdm,hda⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  let φ := ZMod.castHom hdm (ZMod p)
  have ha : φ a=0 := by
    rw [←ZMod.natCast_zmod_val a,map_natCast]
    exact (ZMod.natCast_eq_zero_iff a.val p).mpr hda
  have hs (z : ZMod m) : φ (C z)=φ (C (z+1)) := by
    have he := (edgeOrbit_mem_iff a _ _).mp (hC (mem_image.mpr ⟨z,mem_univ _,rfl⟩))
    rcases he with he|he
    · have hh := congrArg φ he
      rw [map_sub,ha] at hh
      exact (sub_eq_zero.mp hh).symm
    · have hh := congrArg φ he
      rw [map_sub,ha] at hh
      exact sub_eq_zero.mp hh
  have hall (z : ℕ) : φ (C (z:ZMod m))=φ (C 0) := by
    induction z with
    | zero => simp
    | succ z ih =>
      rw [Nat.cast_succ,←hs]
      exact ih
  obtain ⟨x,hx⟩ := hc.surjective 0
  obtain ⟨y,hy⟩ := hc.surjective 1
  have h0 := hall x.val
  have h1 := hall y.val
  rw [ZMod.natCast_zmod_val,hx,map_zero] at h0
  rw [ZMod.natCast_zmod_val,hy,map_one] at h1
  have he : (1:ZMod p)=0 := h1.trans h0.symm
  exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using he))

theorem nonunit_cycle_uses_seam {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (a : ZMod m) (ha : ¬IsUnit a) (h1 : (1:ZMod m)≠ -1)
    (C D : ZMod m→ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hdis : Disjoint (baseCycleCover C) (baseCycleCover D))
    (hcov : baseCycleCover C∪baseCycleCover D=edgeCover {a,1}) :
    ∃ z,s(C z,C (z+1))∈edgeOrbit a := by
  by_contra! h
  have hC : baseCycleCover C⊆edgeOrbit (1:ZMod m) := by
    intro e he
    have hall : e∈edgeCover {a,1} := hcov ▸ mem_union_left _ he
    rw [show edgeCover ({a,1}:Finset (ZMod m))=edgeOrbit a∪edgeOrbit 1 by simp [edgeCover],mem_union] at hall
    rcases hall with hA|hU
    · obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact False.elim (h z hA)
    · exact hU
  have hn : NoOpposite ({1}:Finset (ZMod m)) := by
    intro x hx hy
    have he := mem_singleton.mp hx
    subst x
    exact h1 (mem_singleton.mp hy).symm
  have heq := eq_of_subset_of_card_le hC (by
    rw [base_cycle_card hm C hc.injective,card_edgeOrbit hn (mem_singleton_self 1),ZMod.card])
  have hD : baseCycleCover D⊆edgeOrbit a := by
    intro e he
    have hall : e∈edgeCover {a,1} := hcov ▸ mem_union_right _ he
    rw [show edgeCover ({a,1}:Finset (ZMod m))=edgeOrbit a∪edgeOrbit 1 by simp [edgeCover],mem_union] at hall
    exact hall.resolve_right (fun hu=>disjoint_left.mp hdis (heq.symm ▸ hu) he)
  exact ha (single_direction_cycle_unit a D hd hD)

theorem mapped_grid_seam {m : ℕ} [NeZero m] (hm : 3 ≤ m) (c : Fin m)
    (hno : NoOpposite ({(c.val:ZMod m),1}:Finset (ZMod m)))
    (hne : (c.val:ZMod m) ≠ 1)
    (C : ZMod m→ZMod m) (hc : Function.Bijective C)
    (hCov : baseCycleCover C⊆edgeCover {(c.val:ZMod m),1})
    (h : ∃ z,s(C z,C (z+1))∈edgeOrbit (c.val:ZMod m)) :
    HasHSeam (makeGridCycle hm c C hc hCov) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨i,rfl⟩ := (finArg_bijective m).surjective z
  obtain ⟨x,_,hx⟩ := mem_image.mp hz
  let G := makeGridCycle hm c C hc hCov
  have ht : G.tags i=(true,vertexOf m x) := by
    apply mapped_tag_injective c hno hne
    change Sym2.map (colVal m) (edgeRep c ((makeGridCycle hm c C hc hCov).tags i)) =
      Sym2.map (colVal m) (edgeRep c (true,vertexOf m x))
    rw [makeGridCycle_tag,mapped_tag]
    simp only [colVal_vertex]
    simpa [dir] using hx.symm
  refine ⟨i,?_,?_⟩
  · change (G.tags i).1=true
    rw [ht]
  · have hv := (G.tags i).2.1.isLt
    omega

theorem build_colored_seams {m : ℕ} [NeZero m] (hm : 3 ≤ m) (c : Fin m)
    (hno : NoOpposite ({(c.val:ZMod m),1}:Finset (ZMod m)))
    (hne : (c.val:ZMod m) ≠ 1)
    (C D : ZMod m→ZMod m) (hc : Function.Bijective C) (hd : Function.Bijective D)
    (hdis : Disjoint (baseCycleCover C) (baseCycleCover D))
    (hCov : baseCycleCover C∪baseCycleCover D=edgeCover {(c.val:ZMod m),1})
    (hC : ∃ z,s(C z,C (z+1))∈edgeOrbit (c.val:ZMod m))
    (hD : ∃ z,s(D z,D (z+1))∈edgeOrbit (c.val:ZMod m)) :
    ∃ P : ColoredPair 1 m c,HasHSeam P.first ∧ HasHSeam P.second := by
  refine ⟨colored_one_row hm c hno hne C D hc hd hdis hCov,?_,?_⟩
  · apply mapped_grid_seam hm c hno hne C hc _ hC
    rw [←hCov]; exact subset_union_left
  · apply mapped_grid_seam hm c hno hne D hd _ hD
    rw [←hCov]; exact subset_union_right

theorem odd_base_nonunit {k : ℕ} (hk : 2 ≤ k) (hodd : (k+1)%2=1)
    (c : Fin (k+1)) (hc0 : c.val≠0) (hnu : ¬IsUnit (c.val:ZMod (k+1)))
    (hno : NoOpposite ({(c.val:ZMod (k+1)),1}:Finset (ZMod (k+1)))) :
    ∃ P : ColoredPair 1 (k+1) c,HasHSeam P.first ∧ HasHSeam P.second := by
  have h1 : (c.val:ZMod (k+1)) ≠ 1 := fun h=>hnu (h ▸ isUnit_one)
  have hn1 : (c.val:ZMod (k+1)) ≠ -1 := by
    intro h
    apply hnu
    rw [h]
    exact isUnit_one.neg
  have h0 : (c.val:ZMod (k+1)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt c.isLt,ZMod.val_zero] at hv
    exact hc0 hv
  have h1zero : (1:ZMod (k+1)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega),ZMod.val_zero] at hv
    omega
  obtain ⟨C,D,hC,hD,hdis,hcov⟩ := odd_one_unit k hk hodd _ 1 h0
    h1zero h1 hn1 (Or.inr isUnit_one)
  have hcov' : baseCycleCover C∪baseCycleCover D=edgeCover {(c.val:ZMod (k+1)),1} := hcov
  have hdis' : Disjoint (baseCycleCover C) (baseCycleCover D) := hdis
  have h1n : (1:ZMod (k+1))≠ -1 := fun h=>hno 1 (by simp) (by rw [←h]; simp)
  have hcS := nonunit_cycle_uses_seam (by omega : 3≤k+1) _ hnu h1n C D hC hD hdis' hcov'
  have hdS := nonunit_cycle_uses_seam (by omega : 3≤k+1) _ hnu h1n D C hD hC hdis'.symm (by rw [union_comm]; exact hcov')
  exact build_colored_seams (by omega) c hno h1 C D hC hD hdis' hcov' hcS hdS

#print axioms single_direction_cycle_unit
#print axioms nonunit_cycle_uses_seam
#print axioms mapped_grid_seam
#print axioms build_colored_seams
#print axioms odd_base_nonunit
end CompositeMixedBaseCycles
