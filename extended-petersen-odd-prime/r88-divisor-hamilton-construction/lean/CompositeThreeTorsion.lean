/- SPDX-License-Identifier: MIT -/
import CompositeUnitNormalize

namespace CompositeThreeTorsion
open EPGOrbit EPGGeneral CompositeUnitNormalize
abbrev V (k : ℕ) := ZMod (4*k+1)

/-- The only nonzero residues killed by three, when N=3*A, are A and -A. -/
theorem three_torsion_sign {k A : ℕ} (hn : 4*k+1=A*3)
    (a : V k) (ha : a≠0) (h3 : (3:V k)*a=0) :
    a=(A:V k) ∨ a=-(A:V k) := by
  have hz : ((3*a.val:ℕ):V k)=0 := by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using h3
  have hd := (ZMod.natCast_eq_zero_iff (3*a.val) (4*k+1)).mp hz
  obtain ⟨j,hj⟩ := hd
  have hmul : 3*a.val=3*(A*j) := by
    calc
      3*a.val=(4*k+1)*j := hj
      _=(A*3)*j := congrArg (fun n : ℕ => n*j) hn
      _=3*(A*j) := by ring
  have hv : a.val=A*j := Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have hjne : j≠0 := by
    intro he
    have h0 : a.val=0 := by simp [hv,he]
    exact ha ((ZMod.val_eq_zero a).mp h0)
  have hjlt : j<3 := by
    by_contra hh
    have hbound := Nat.mul_le_mul_left A (by omega : 3≤j)
    have hbad : 4*k+1≤a.val := hn.le.trans (hbound.trans hv.ge)
    exact (not_le_of_gt a.val_lt) hbad
  have hcast : a=((A*j:ℕ):V k) := by rw [←hv,ZMod.natCast_zmod_val]
  have hN : ((A*3:ℕ):V k)=0 := by rw [←hn]; exact ZMod.natCast_self _
  rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
  · exact Or.inl (by simpa using hcast)
  · right
    rw [hcast]
    push_cast at hN ⊢
    linear_combination hN

/-- Any normalized nonzero three-torsion direction can reuse a divisor
pair decomposition with step A. Expanded by sign, not by an unproved BFM axiom. -/
theorem normalized_three_torsion_pair {k A : ℕ} (hn : 4*k+1=A*3)
    (hpair : PairDecomp k (A:V k) 1)
    (a : V k) (ha : a≠0) (h3 : (3:V k)*a=0) :
    PairDecomp k a 1 := by
  rcases three_torsion_sign hn a ha h3 with rfl | he
  · exact hpair
  · rw [he]
    apply pair_neg_left (a:=-(A:V k))
    simpa only [neg_neg] using hpair

/-- Order-three directions paired with any unit, after explicit unit
normalization, are reduced to the same one normalized divisor pair. -/
theorem three_torsion_unit_pair {k A : ℕ} (hn : 4*k+1=A*3)
    (hpair : PairDecomp k (A:V k) 1)
    (a b : V k) (ha : a≠0) (h3 : (3:V k)*a=0) (hb : IsUnit b) :
    PairDecomp k a b := by
  obtain ⟨u,hu⟩ := hb
  let d := a*(↑u⁻¹:V k)
  have hda : d*(u:V k)=a := by simp [d,mul_assoc]
  have hdn : d≠0 := by intro he; rw [he,zero_mul] at hda; exact ha hda.symm
  have hd3 : (3:V k)*d=0 := by
    change (3:V k)*(a*(↑u⁻¹:V k))=0
    rw [←mul_assoc,h3,zero_mul]
  have h := pair_mulUnit u (normalized_three_torsion_pair hn hpair d hdn hd3)
  rw [hda,one_mul,hu] at h
  exact h

#print axioms three_torsion_sign
#print axioms normalized_three_torsion_pair
#print axioms three_torsion_unit_pair
end CompositeThreeTorsion
