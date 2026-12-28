/- SPDX-License-Identifier: MIT -/
import ThreeRectangleTransport

namespace ZeroShiftNormalize
open ThreeRectangleTransport

theorem crt_normalize (d L a b c : ℕ) (hL : 1 < L)
    (hodd : Odd L) (hcop : d.Coprime L) (ha : L ∣ a)
    (hb : b.Coprime L) (hc : c.Coprime L)
    (hne : ((d*c : ℕ) : ZMod (d*L)) ≠ (d*b : ℕ))
    (hneg : ((d*c : ℕ) : ZMod (d*L)) ≠ -((d*b : ℕ) : ZMod (d*L))) :
    ∃ u : (ZMod (d*L))ˣ, ∃ t : ℕ,
      3 ≤ t ∧ t ≤ L-2 ∧ Odd t ∧ t.Coprime L ∧
      (a : ZMod (d*L)) * u = a ∧
      ((d*b : ℕ) : ZMod (d*L)) * u = d ∧
      (((d*c : ℕ) : ZMod (d*L)) * u = (d*t : ℕ) ∨
       ((d*c : ℕ) : ZMod (d*L)) * u = -((d*t : ℕ) : ZMod (d*L))) := by
  let : NeZero L := ⟨by omega⟩
  let : Fact (1 < L) := ⟨hL⟩
  let e := ZMod.chineseRemainder hcop
  let B := ZMod.unitOfCoprime b hb
  let C := ZMod.unitOfCoprime c hc
  let u : (ZMod (d*L))ˣ := ⟨e.symm (1, ↑B⁻¹), e.symm (1, ↑B),
    by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩
  have hu : e (u : ZMod (d*L)) = (1, ↑B⁻¹) := e.apply_symm_apply _
  have hnat (x : ℕ) : e (x : ZMod (d*L)) = ((x : ZMod d), (x : ZMod L)) := by
    rw [map_natCast]
    rfl
  have ha0 : (a : ZMod L) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ha
  have hbu : (b : ZMod L) * ↑B⁻¹ = 1 := by
    change (B : ZMod L) * ↑B⁻¹ = 1
    exact B.mul_inv
  have hdu : ((d*b : ℕ) : ZMod (d*L)) * u = d := by
    apply e.injective
    rw [map_mul,hu,hnat,hnat]
    simp [Nat.cast_mul, hbu, mul_assoc]
  have hau : (a : ZMod (d*L)) * u = a := by
    apply e.injective
    rw [map_mul, hu, hnat]
    simp [ha0]
  let v : (ZMod L)ˣ := C * B⁻¹
  have hcv : (c : ZMod L) * ↑B⁻¹ = (v : ZMod L) := by simp [v,C]
  have hv1 : (v : ZMod L) ≠ 1 := by
    intro h
    apply hne
    apply (Units.mul_left_inj u).mp
    rw [hdu]
    apply e.injective
    rw [map_mul,hu,hnat,hnat]
    simp [Nat.cast_mul, mul_assoc, hcv,h]
  have hvn : (v : ZMod L) ≠ -1 := by
    intro h
    apply hneg
    apply (Units.mul_left_inj u).mp
    rw [neg_mul,hdu]
    apply e.injective
    rw [map_mul,hu,hnat,map_neg,hnat]
    simp [Nat.cast_mul,mul_assoc,hcv,h]
  let r := (v : ZMod L).val
  have hrlt : r < L := ZMod.val_lt _
  have hrc : (r : ZMod L) = v := ZMod.natCast_zmod_val _
  have hr0 : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz,Nat.cast_zero] at hrc
    exact (Units.ne_zero v) hrc.symm
  have hr1 : 1 < r := by
    by_contra! h
    have he : r = 1 := by omega
    rw [he,Nat.cast_one] at hrc
    exact hv1 hrc.symm
  have hrn : r < L-1 := by
    by_contra! h
    have he : r = L-1 := by omega
    rw [he,Nat.cast_sub (by omega : 1≤L),Nat.cast_one,ZMod.natCast_self,zero_sub] at hrc
    exact hvn hrc.symm
  have hrcop : r.Coprime L := (ZMod.isUnit_iff_coprime r L).mp (by rw [hrc]; exact v.isUnit)
  by_cases ho : Odd r
  · refine ⟨u,r,?_,by omega,ho,hrcop,hau,hdu,Or.inl ?_⟩
    · obtain ⟨m,hm⟩ := ho
      omega
    · apply e.injective
      rw [map_mul,hu,hnat,hnat]
      simp [Nat.cast_mul,mul_assoc,hcv,hrc]
  · let t := L-r
    have ht : Odd t := by
      obtain ⟨m,hm⟩:=hodd
      have hre := Nat.not_odd_iff_even.mp ho
      obtain ⟨j,hj⟩:=hre
      refine ⟨m-j,?_⟩
      dsimp [t]
      omega
    have htc : (t : ZMod L) = -(v : ZMod L) := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : r≤L), ZMod.natCast_self,zero_sub,hrc]
    have htcop : t.Coprime L := (ZMod.isUnit_iff_coprime t L).mp (by rw [htc]; exact v.isUnit.neg)
    refine ⟨u,t,?_,?_,ht,htcop,hau,hdu,Or.inr ?_⟩
    · obtain ⟨m,hm⟩:=ht
      dsimp [t] at *
      omega
    · dsimp [t]
      omega
    · apply e.injective
      rw [map_mul,hu,hnat,map_neg,hnat]
      simp [Nat.cast_mul,mul_assoc,hcv,htc]

/-- Any normalized keyed decomposition gives the arbitrary zero-shift
decomposition. All three specified key origins are transported by the
same unit, and the negative direction uses its reversed edge origin. -/
theorem normalized_zero_suffices (k d L a b c : ℕ) (hn : 4*k+1 = d*L)
    (hL : 1 < L) (hodd : Odd L) (hcop : d.Coprime L) (ha : L ∣ a)
    (hb : b.Coprime L) (hc : c.Coprime L)
    (hne : ((d*c : ℕ) : V k) ≠ (d*b : ℕ))
    (hneg : ((d*c : ℕ) : V k) ≠ -((d*b : ℕ) : V k))
    (h : ∀ t : ℕ, 3 ≤ t → t ≤ L-2 → Odd t → t.Coprime L →
      ∀ x y z : V k, KeyedTriple k a d (d*t : ℕ) x y z) :
    ∀ x y z : V k, KeyedTriple k a (d*b : ℕ) (d*c : ℕ) x y z := by
  have hne' : ((d*c : ℕ) : ZMod (d*L)) ≠ (d*b : ℕ) := by
    rw [← hn]
    exact hne
  have hneg' : ((d*c : ℕ) : ZMod (d*L)) ≠ -((d*b : ℕ) : ZMod (d*L)) := by
    rw [← hn]
    exact hneg
  have H : ∃ u : (V k)ˣ, ∃ t : ℕ,
      3 ≤ t ∧ t ≤ L-2 ∧ Odd t ∧ t.Coprime L ∧
      (a : V k) * u = a ∧
      ((d*b : ℕ) : V k) * u = d ∧
      (((d*c : ℕ) : V k) * u = (d*t : ℕ) ∨
       ((d*c : ℕ) : V k) * u = -((d*t : ℕ) : V k)) := by
    unfold V
    rw [hn]
    exact crt_normalize d L a b c hL hodd hcop ha hb hc hne' hneg'
  obtain ⟨u,t,ht3,htL,hto,htc,hau,hbu,hcu⟩:=H
  intro x y z
  have h_scaled : KeyedTriple k ((a : V k)*u) (((d*b : ℕ) : V k)*u)
      (((d*c : ℕ) : V k)*u) (x*u) (y*u) (z*u) := by
    rw [hau,hbu]
    rcases hcu with hp | hm
    · rw [hp]
      exact h t ht3 htL hto htc _ _ _
    · rw [hm]
      apply triple_neg_third
      simpa [sub_eq_add_neg] using h t ht3 htL hto htc (x*u) (y*u) (z*u-((d*t : ℕ) : V k))
  simpa [mul_assoc] using triple_scale k u⁻¹ _ _ _ _ _ _ h_scaled

#print axioms crt_normalize
#print axioms normalized_zero_suffices
end ZeroShiftNormalize
