/- SPDX-License-Identifier: MIT -/
import CompositeMixedBaseCycles

namespace CompositeNonparallelBase
open Finset EPGOrbit CompositeColoredGrid CompositeMixedBaseCycles CompositeTwistBase CompositeTwistBaseCover

theorem odd_noOpposite_base (m : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : m%2=1)
    (a : ZMod m) (ha0 : a≠0) (ha1 : a≠1) (han1 : a≠ -1) :
    NoOpposite ({a,1}:Finset (ZMod m)) := by
  have hu : IsUnit (2:ZMod m) := by
    change IsUnit ((2:ℕ):ZMod m)
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hself (x : ZMod m) (hx : x≠0) : x≠ -x := by
    intro h
    have h2 : (2:ZMod m)*x=0 := by linear_combination h
    exact hx ((IsUnit.mul_right_inj hu).mp (h2.trans (mul_zero _).symm))
  have h1 : (1:ZMod m)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_one'' (by omega),ZMod.val_zero] at hv
    omega
  intro z hz hn
  rcases mem_insert.mp hz with rfl|hz
  · rcases mem_insert.mp hn with hh|hh
    · exact hself _ ha0 hh.symm
    · exact han1 (neg_eq_iff_eq_neg.mp (mem_singleton.mp hh))
  · have he := mem_singleton.mp hz
    subst z
    rcases mem_insert.mp hn with hh|hh
    · exact han1 hh.symm
    · exact hself 1 h1 (mem_singleton.mp hh).symm

theorem odd_base_unit (m : ℕ) [NeZero m] (hm : 3 ≤ m)
    (c : Fin m) (hu : IsUnit (c.val:ZMod m)) (hc1 : (c.val:ZMod m)≠1)
    (hcn1 : (c.val:ZMod m)≠ -1)
    (hno : NoOpposite ({(c.val:ZMod m),1}:Finset (ZMod m))) :
    ∃ P : ColoredPair 1 m c,HasHSeam P.first ∧ HasHSeam P.second := by
  have hco : m.Coprime c.val := ((ZMod.isUnit_iff_coprime c.val m).mp hu).symm
  obtain ⟨u,hmod,_⟩ := CompositeTwistedCoordinates.twist_inverse m c.val (by omega) hco
  let d:=u.val
  have hcast : (d:ZMod m)*(c.val:ZMod m)=1 := by
    have h : ((c.val*d:ℕ):ZMod m)=((1:ℕ):ZMod m) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [Nat.cast_mul,mul_comm] using h
  have hc0 : c.val≠0 := by
    intro h
    rw [h,Nat.cast_zero,mul_zero] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_zero,ZMod.val_one'' (by omega)] at hv
    omega
  have hct : 2 ≤ c.val := by
    by_contra! h
    have heq : c.val=1 := by omega
    exact hc1 (by simp [heq])
  have hcM : c.val+1 < m := by
    by_contra! h
    have heq : c.val+1=m := by have := c.isLt; omega
    have hz : (c.val:ZMod m)+1=0 := by rw [←Nat.cast_one,←Nat.cast_add,heq,ZMod.natCast_self]
    exact hcn1 (eq_neg_of_add_eq_zero_left hz)
  have hd0 : d≠0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_zero,ZMod.val_one'' (by omega)] at hv
    omega
  have hd1 : d≠1 := by
    intro h
    rw [h,Nat.cast_one,one_mul] at hcast
    exact hc1 hcast
  have hdM : d+1 < m := by
    by_contra! h
    have heq : d+1=m := by have := u.isLt; dsimp [d] at *; omega
    have hz : (d:ZMod m)+1=0 := by rw [←Nat.cast_one,←Nat.cast_add,heq,ZMod.natCast_self]
    have hdneg : (d:ZMod m)= -1 := eq_neg_of_add_eq_zero_left hz
    rw [hdneg,neg_one_mul] at hcast
    exact hcn1 (neg_eq_iff_eq_neg.mp hcast)
  obtain ⟨C,D,hC,hD,hEC,hED⟩ := base_switched_cycles m c.val d hct hcM (by omega) hdM hcast
  obtain ⟨hdis,hcov,_,_⟩ := base_exact_classes hm (c.val:ZMod m) hno hc1 C D hC hD hEC hED
  obtain ⟨hF,hS⟩ := base_origin_index hm (c.val:ZMod m) hno hc1 C D hC hD hEC hED
  obtain ⟨x,hx⟩ := hF 0 (Or.inl rfl)
  have h20 : (2:ZMod m)≠0 := CompositeGeneralTwistPair.twist_two_ne_zero m hm
  have h21 : (2:ZMod m)≠1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show (2:ZMod m)=((2:ℕ):ZMod m) by rfl,ZMod.val_natCast_of_lt (by omega),ZMod.val_one'' (by omega)] at hv
    omega
  obtain ⟨y,hy⟩ := hS 2 h20 h21
  exact build_colored_seams hm c hno hc1 C D hC hD hdis hcov
    ⟨x,by rw [hx]; exact mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    ⟨y,by rw [hy]; exact mem_image.mpr ⟨2,mem_univ _,rfl⟩⟩

/-- Nondegenerate one-row colored base with nonempty seam sets on both
cycles, for every odd column modulus. Unit and nonunit twists are
handled separately. -/
theorem odd_base_nonparallel (m : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : m%2=1)
    (c : Fin m) (hc0 : (c.val:ZMod m)≠0) (hc1 : (c.val:ZMod m)≠1)
    (hcn1 : (c.val:ZMod m)≠ -1) :
    ∃ P : ColoredPair 1 m c,HasHSeam P.first ∧ HasHSeam P.second := by
  have hno := odd_noOpposite_base m hm hodd _ hc0 hc1 hcn1
  by_cases hu : IsUnit (c.val:ZMod m)
  · exact odd_base_unit m hm c hu hc1 hcn1 hno
  · cases m with
    | zero => omega
    | succ k =>
      exact odd_base_nonunit (k:=k) (by omega) hodd c
        (fun h=>hc0 (by simp [h])) hu hno

#print axioms odd_noOpposite_base
#print axioms odd_base_unit
#print axioms odd_base_nonparallel
end CompositeNonparallelBase
