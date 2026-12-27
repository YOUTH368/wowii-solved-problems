/- SPDX-License-Identifier: MIT -/
import CompositeAllSemiprimeDefault
import CompositeMatchingSafeEven

namespace CompositeThreeSignedPartner
open Finset CompositeSemiprimePartner CompositeThreeSemiprimePartner
open CompositeMatchingSafeEven CompositeUnitNormalize CompositeParityMatchingEPG
open CompositeAllSemiprimeDefault EPGOrbit

/-- A parity-preserving unit matching chosen to leave adjacent reserve
ranks in the middle band. Odd multiples of 3 normally move up by two;
even multiples move down by two. The only two necessary odd repairs
are collision with q and crossing the folded endpoint. -/
def threeSignedPartner (k q a : ℕ) : ℕ :=
  if 3∣a then
    if a%2=0 ∨ a+2=q ∨ 2*k<a+2 then a-2 else a+2
  else 1

theorem three_signed_partner_shape (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (ha : a∈Icc 1 (2*k))
    (hnu : ¬(4*k+1).Coprime a) :
    let b := threeSignedPartner k q a
    (3∣a ∧ a%2=0 ∧ b=a-2 ∧ b%3=1 ∧ b%2=0) ∨
    (3∣a ∧ a%2=1 ∧ (a+2=q ∨ 2*k<a+2) ∧ b=a-2 ∧ b%3=1 ∧ b%2=1 ∧ 1<b) ∨
    (3∣a ∧ a%2=1 ∧ b=a+2 ∧ b%3=2 ∧ b%2=1) ∨
    (a=q ∧ b=1 ∧ b%2=1) := by
  dsimp only
  have ha' := mem_Icc.mp ha
  by_cases h3 : 3∣a
  · have ha3 := Nat.le_of_dvd (by omega : 0<a) h3
    have haMod := Nat.mod_eq_zero_of_dvd h3
    by_cases he : a%2=0
    · left
      simp only [threeSignedPartner,if_pos h3,if_pos (Or.inl he : a%2=0 ∨ a+2=q ∨ 2*k<a+2)]
      exact ⟨h3,he,True.intro,by omega,by omega⟩
    · by_cases hrepair : a+2=q ∨ 2*k<a+2
      · right; left
        simp only [threeSignedPartner,if_pos h3,if_pos (Or.inr hrepair : a%2=0 ∨ a+2=q ∨ 2*k<a+2)]
        exact ⟨h3,by omega,hrepair,True.intro,by omega,by omega,by omega⟩
      · right; right; left
        have hno : ¬(a%2=0 ∨ a+2=q ∨ 2*k<a+2) := by omega
        simp only [threeSignedPartner,if_pos h3,if_neg hno]
        exact ⟨h3,by omega,True.intro,by omega,by omega⟩
  · right; right; right
    have he := three_nonunit_q_eq k q a hn hq ha hnu h3
    exact ⟨he,by simp [threeSignedPartner,h3],by simp [threeSignedPartner,h3]⟩

theorem three_signed_partner_spec (k q a : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (ha : a∈Icc 1 (2*k))
    (hnu : ¬(4*k+1).Coprime a) :
    let b := threeSignedPartner k q a
    b∈Icc 1 (2*k) ∧ (4*k+1).Coprime b ∧ b%2=a%2 := by
  dsimp only
  let b := threeSignedPartner k q a
  have ha' := mem_Icc.mp ha
  have hqodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hshape := three_signed_partner_shape k q a hn hq hq11 ha hnu
  change _ ∨ _ ∨ _ ∨ _ at hshape
  have hpos : 0<b := by
    rcases hshape with ⟨hd,_,hb,_,_⟩|⟨hd,_,_,hb,_,_,_⟩|⟨_,_,hb,_,_⟩|⟨_,hb,_⟩
    · have hm := Nat.le_of_dvd (by omega : 0<a) hd
      omega
    · have hm := Nat.le_of_dvd (by omega : 0<a) hd
      omega
    · omega
    · omega
  have hfold : b≤2*k := by
    rcases hshape with ⟨_,_,hb,_,_⟩|⟨_,_,_,hb,_,_,_⟩|⟨hd,ho,hb,_,_⟩|⟨_,hb,_⟩
    · omega
    · omega
    · have hno : ¬(a%2=0 ∨ a+2=q ∨ 2*k<a+2) := by
        intro h
        have hep : b=a-2 := by simp [b,threeSignedPartner,hd,h]
        omega
      omega
    · omega
  have hpar : b%2=a%2 := by
    rcases hshape with ⟨_,ha0,_,_,hb0⟩|⟨_,ha1,_,_,_,hb1,_⟩|⟨_,ha1,_,_,hb1⟩|⟨he,hb,hb1⟩ <;> omega
  have h3 : ¬3∣b := by
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rcases hshape with ⟨_,_,_,hm',_⟩|⟨_,_,_,_,hm',_,_⟩|⟨_,_,_,hm',_⟩|⟨_,hb,_⟩ <;> omega
  have hneq : b≠q := by
    intro he
    rcases hshape with ⟨_,_,_,_,hb0⟩|⟨_,_,_,hb,_,_,_⟩|⟨hd,_,hb,_,_⟩|⟨_,hb,_⟩
    · omega
    · omega
    · have hep : b=a-2 := by
        have hr : a+2=q := by omega
        simp [b,threeSignedPartner,hd,hr]
      omega
    · omega
  have hqnd : ¬q∣b := not_dvd_two_interval hq.pos hpos (by omega) hneq
  have hunit : (4*k+1).Coprime b := by
    rw [hn]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).mul_left
      (hq.coprime_iff_not_dvd.mpr hqnd)
  exact ⟨mem_Icc.mpr ⟨by omega,hfold⟩,hunit,hpar⟩

theorem three_signed_partner_injOn (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) :
    Set.InjOn (threeSignedPartner k q) {a | a∈Icc 1 (2*k) ∧ ¬(4*k+1).Coprime a} := by
  intro a ha b hb he
  have hs := three_signed_partner_shape k q a hn hq hq11 ha.1 ha.2
  have ht := three_signed_partner_shape k q b hn hq hq11 hb.1 hb.2
  dsimp only at hs ht
  rcases hs with ⟨_,_,ha1,ha2,ha3⟩|⟨_,_,_,ha1,ha2,ha3,ha4⟩|⟨_,_,ha1,ha2,ha3⟩|⟨ha1,ha2,ha3⟩ <;>
    rcases ht with ⟨_,_,hb1,hb2,hb3⟩|⟨_,_,_,hb1,hb2,hb3,hb4⟩|⟨_,_,hb1,hb2,hb3⟩|⟨hb1,hb2,hb3⟩ <;> omega

/-- The middle adjacent odd/even pair is neither a nonunit nor in the
image of the alternative matching. -/
theorem three_signed_middle_unprotected (k q i : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) (hi : i%3=1)
    (hl : q<2*i-1) (hu : 2*i+4≤2*k) :
    ¬MatchingProtected k (threeSignedPartner k q) (2*i-1) ∧
    ¬MatchingProtected k (threeSignedPartner k q) (2*i) := by
  have hunit (d : ℕ) (hdlo : q<d) (hdhi : d≤2*k) (hd3 : d%3≠0) :
      (4*k+1).Coprime d := by
    rw [hn]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h => hd3 (Nat.mod_eq_zero_of_dvd h))).mul_left
      (hq.coprime_iff_not_dvd.mpr (not_dvd_two_interval hq.pos (by omega) (by omega) (by omega)))
  constructor
  · intro hp
    rcases hp with hnu|⟨a,ha,hnu,he⟩
    · exact hnu (hunit _ hl (by omega) (by omega))
    · have hs := three_signed_partner_shape k q a hn hq hq11 ha hnu
      dsimp only at hs
      rcases hs with ⟨_,_,_,_,hb0⟩|⟨_,_,hr,hb,_,_,_⟩|⟨_,_,_,hb3,_⟩|⟨_,hb,_⟩ <;> omega
  · intro hp
    rcases hp with hnu|⟨a,ha,hnu,he⟩
    · exact hnu (hunit _ (by omega) (by omega) (by omega))
    · have hs := three_signed_partner_shape k q a hn hq hq11 ha hnu
      dsimp only at hs
      rcases hs with ⟨_,_,_,hb3,_⟩|⟨_,_,_,_,_,hb1,_⟩|⟨_,_,_,_,hb1⟩|⟨_,hb,_⟩ <;> omega

theorem three_signed_parity_matching (k q : ℕ) (hn : 4*k+1=3*q)
    (hq : q.Prime) (hq11 : 11≤q) : ParityMatching k (threeSignedPartner k q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha hnu
    obtain ⟨hb,_,hp⟩ := three_signed_partner_spec k q a hn hq hq11 ha hnu
    exact ⟨hb,hp⟩
  · intro a ha hnu
    exact (three_signed_partner_spec k q a hn hq hq11 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact three_signed_partner_injOn k q hn hq hq11 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    let b := threeSignedPartner k q a
    obtain ⟨hb,hcu,_⟩ := three_signed_partner_spec k q a hn hq hq11 ha hnu
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    have hvalA : (a:CompositeUnitNormalize.V k).val=a := ZMod.val_natCast_of_lt (by omega)
    have hvalB : (b:CompositeUnitNormalize.V k).val=b := ZMod.val_natCast_of_lt (by omega)
    have hposA : (a:CompositeUnitNormalize.V k)∈positiveLengths (4*k+1) := (mem_positiveLengths_iff _).mpr
      (by rw [hvalA]; constructor <;> omega)
    have hposB : (b:CompositeUnitNormalize.V k)∈positiveLengths (4*k+1) := (mem_positiveLengths_iff _).mpr
      (by rw [hvalB]; constructor <;> omega)
    have hbu : IsUnit (b:CompositeUnitNormalize.V k) := (ZMod.isUnit_iff_coprime b (4*k+1)).mpr hcu.symm
    have hau : ¬IsUnit (a:CompositeUnitNormalize.V k) := fun hu => hnu ((ZMod.isUnit_iff_coprime a (4*k+1)).mp hu).symm
    have hne : (a:CompositeUnitNormalize.V k)≠(b:CompositeUnitNormalize.V k) := fun he => hau (he ▸ hbu)
    have hop : (a:CompositeUnitNormalize.V k)≠-(b:CompositeUnitNormalize.V k) := fun he => positiveLengths_noOpposite _ hposB (he ▸ hposA)
    apply three_prime_one_unit k q hn hq (by omega)
    · intro he
      have hv := congrArg ZMod.val he
      rw [hvalA,ZMod.val_zero] at hv
      omega
    · intro he
      have hv := congrArg ZMod.val he
      rw [hvalB,ZMod.val_zero] at hv
      omega
    · exact hne
    · exact hop
    · exact Or.inr hbu

#print axioms three_signed_partner_shape
#print axioms three_signed_partner_spec
#print axioms three_signed_partner_injOn
#print axioms three_signed_middle_unprotected
#print axioms three_signed_parity_matching
end CompositeThreeSignedPartner
