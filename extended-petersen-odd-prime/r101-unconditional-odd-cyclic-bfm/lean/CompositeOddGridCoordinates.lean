/- SPDX-License-Identifier: MIT -/
import CompositeTwistedCoordinates

namespace CompositeOddGridCoordinates
open CompositeTwistedCoordinates

/-- Actual arbitrary-generator coordinates in the cyclic group of order n. -/
def generalCoord (n A m d b : ℕ) (p : Fin A × Fin m) : ZMod n :=
  (p.1.val*b+A*(d*p.2.val) : ℕ)

theorem generalCoord_injective (n A m d b : ℕ) (hn : n=A*m) (hA : 0 < A)
    (hd : m.Coprime d) (hb : A.Coprime b) : Function.Injective (generalCoord n A m d b) := by
  intro x y he
  rcases x with ⟨r,j⟩
  rcases y with ⟨s,l⟩
  have he' : ((r.val*b+A*(d*j.val):ℕ):ZMod n)=((s.val*b+A*(d*l.val):ℕ):ZMod n) := he
  have hmod : r.val*b+A*(d*j.val) ≡ s.val*b+A*(d*l.val) [MOD A*m] := by
    rw [←hn]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he'
  have hrow := Nat.ModEq.of_mul_right m hmod
  change (r.val*b+A*(d*j.val))%A=(s.val*b+A*(d*l.val))%A at hrow
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at hrow
  have hrow' : b*r.val ≡ b*s.val [MOD A] := by
    change (b*r.val)%A=(b*s.val)%A
    simpa only [mul_comm] using hrow
  have hs := Nat.ModEq.cancel_left_of_coprime hb hrow'
  have hre : r=s := Fin.ext (by
    change r.val%A=s.val%A at hs
    simpa only [Nat.mod_eq_of_lt r.isLt,Nat.mod_eq_of_lt s.isLt] using hs)
  subst s
  have hcol : A*(d*j.val) ≡ A*(d*l.val) [MOD A*m] := Nat.ModEq.add_left_cancel' _ hmod
  have hcolM : d*j.val ≡ d*l.val [MOD m] := Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hA) hcol
  have heq : j.val ≡ l.val [MOD m] := Nat.ModEq.cancel_left_of_coprime hd hcolM
  change j.val%m=l.val%m at heq
  rw [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt l.isLt] at heq
  exact Prod.ext rfl (Fin.ext heq)

theorem generalCoord_bijective (n A m d b : ℕ) (hn0 : 0 < n) (hn:n=A*m)
    (hA : 0 < A) (hd:m.Coprime d) (hb:A.Coprime b) : Function.Bijective (generalCoord n A m d b) := by
  let : NeZero n := ⟨by omega⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨generalCoord_injective n A m d b hn hA hd hb,by simp [Fintype.card_prod,ZMod.card,hn]⟩

theorem general_twist_exists (m d b : ℕ) (hm : 0 < m) (hd : m.Coprime d) :
    ∃ c : Fin m, d*c.val ≡ b [MOD m] := by
  obtain ⟨u,hu,_⟩ := twist_inverse m d hm hd
  let c : Fin m := ⟨(b*u.val)%m,Nat.mod_lt _ hm⟩
  refine ⟨c,?_⟩
  change d*((b*u.val)%m) ≡ b [MOD m]
  have h := (Nat.mod_modEq (b*u.val) m).mul_left d
  apply h.trans
  simpa only [mul_assoc,mul_left_comm,mul_one] using hu.mul_left b

theorem general_column_mod (n A m d b r j : ℕ) (hn:n=A*m) :
    ((r*b+A*(d*(j%m)):ℕ):ZMod n)=((r*b+A*(d*j):ℕ):ZMod n) := by
  have hM : j%m ≡ j [MOD m] := Nat.mod_modEq _ _
  have hAM : A*(d*(j%m)) ≡ A*(d*j) [MOD A*m] := (hM.mul_left d).mul_left' A
  have h := hAM.add_left (r*b)
  rw [←hn] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem general_vertical_edge (n A m d b : ℕ) (hn:n=A*m) (hm:0 < m)
    (r:Fin A) (j:Fin m) :
    generalCoord n A m d b (r,⟨(j.val+1)%m,Nat.mod_lt _ hm⟩)=
      generalCoord n A m d b (r,j)+(A*d:ℕ) := by
  unfold generalCoord
  change ((r.val*b+A*(d*((j.val+1)%m)):ℕ):ZMod n)=
    ((r.val*b+A*(d*j.val):ℕ):ZMod n)+((A*d:ℕ):ZMod n)
  rw [general_column_mod n A m d b r.val (j.val+1) hn]
  push_cast
  ring

theorem general_horizontal_edge (n A m d b : ℕ) (r:Fin A) (j:Fin m) (hr:r.val+1 < A) :
    generalCoord n A m d b (⟨r.val+1,hr⟩,j)=generalCoord n A m d b (r,j)+(b:ℕ) := by
  unfold generalCoord
  push_cast
  ring

theorem general_wrap_edge (n A m d b : ℕ) (hn:n=A*m) (hA:0 < A) (hm:0 < m)
    (r:Fin A) (j c:Fin m) (hr:r.val+1=A) (hc:d*c.val ≡ b [MOD m]) :
    generalCoord n A m d b (⟨0,hA⟩,⟨(j.val+c.val)%m,Nat.mod_lt _ hm⟩)=
      generalCoord n A m d b (r,j)+(b:ℕ) := by
  have hcAM : A*(d*c.val) ≡ A*b [MOD A*m] := hc.mul_left' A
  rw [←hn] at hcAM
  have hcCast : ((A*(d*c.val):ℕ):ZMod n)=((A*b:ℕ):ZMod n) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcAM
  have hrCast : (r.val:ZMod n)+1=(A:ZMod n) := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x : ℕ => (x:ZMod n)) hr
  unfold generalCoord
  change ((0*b+A*(d*((j.val+c.val)%m)):ℕ):ZMod n)=
    ((r.val*b+A*(d*j.val):ℕ):ZMod n)+(b:ZMod n)
  rw [general_column_mod n A m d b 0 (j.val+c.val) hn]
  push_cast at hcCast ⊢
  calc
    (0:ZMod n)*(b:ZMod n)+(A:ZMod n)*((d:ZMod n)*((j.val:ZMod n)+(c.val:ZMod n)))=
      (A:ZMod n)*((d:ZMod n)*(j.val:ZMod n))+(A:ZMod n)*((d:ZMod n)*(c.val:ZMod n)) := by ring
    _ = (A:ZMod n)*((d:ZMod n)*(j.val:ZMod n))+(A:ZMod n)*(b:ZMod n) := by rw [hcCast]
    _ = (r.val:ZMod n)*(b:ZMod n)+(A:ZMod n)*((d:ZMod n)*(j.val:ZMod n))+(b:ZMod n) := by rw [←hrCast]; ring

#print axioms generalCoord_injective
#print axioms generalCoord_bijective
#print axioms general_twist_exists
#print axioms general_column_mod
#print axioms general_vertical_edge
#print axioms general_horizontal_edge
#print axioms general_wrap_edge
end CompositeOddGridCoordinates
