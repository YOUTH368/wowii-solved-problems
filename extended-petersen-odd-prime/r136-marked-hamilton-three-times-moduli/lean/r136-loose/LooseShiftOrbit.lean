/- SPDX-License-Identifier: MIT -/
import LooseCyclicCoordinates
namespace LooseShiftOrbit
open LooseCyclicCoordinates

def sigma {L:ℕ} (a:ℕ) (r:ZMod L):ZMod L := r+(a:ZMod L)

theorem shift_residue {g L a:ℕ} [NeZero g] (h:g∣L) (ha:g∣a) (x:ZMod L) :
    rho h (sigma a x)=rho h x := by
  rw [sigma,map_add,rho_nat]
  obtain ⟨t,rfl⟩:=ha
  simp

theorem shift_iterate {L:ℕ} (a t:ℕ) (x:ZMod L) :
    (sigma a)^[t] x=x+(t:ZMod L)*(a:ZMod L) := by
  induction t with
  | zero=>simp
  | succ t ih=>rw [Function.iterate_succ_apply',ih,sigma];simp [add_mul,add_assoc]

theorem orbit_full {g L a:ℕ} [NeZero g] [NeZero L] (h:g∣L) (hg:g=a.gcd L)
    (x y:ZMod L) (hxy:rho h x=rho h y) : ∃t:ℕ,(sigma a)^[t] x=y := by
  let z:=y-x
  have hz:rho h z=0:=by simp [z,hxy]
  have hzcast:(z.val:ZMod g)=0:=by rw [←rho_nat h z.val,ZMod.natCast_zmod_val,hz]
  have hzd:g∣z.val:=by
    have hh:=congrArg ZMod.val hzcast
    change ((z.val:ℕ):ZMod g).val=(0:ZMod g).val at hh
    rw [ZMod.val_natCast,ZMod.val_zero] at hh
    exact Nat.dvd_iff_mod_eq_zero.mpr hh
  obtain ⟨u,hu⟩:=hzd
  have hmul:(a:ZMod L)*(a:ZMod L)⁻¹=(g:ZMod L):=by
    rw [ZMod.mul_inv_eq_gcd,ZMod.val_natCast,hg,←Nat.gcd_rec L a,Nat.gcd_comm L a]
  let w:ZMod L := (u:ZMod L)*(a:ZMod L)⁻¹
  refine ⟨w.val,?_⟩
  rw [shift_iterate,ZMod.natCast_zmod_val]
  have hw:w*(a:ZMod L)=z:=by
    rw [←ZMod.natCast_zmod_val z,hu,Nat.cast_mul]
    dsimp [w]
    rw [mul_assoc,mul_comm ((a:ZMod L)⁻¹) _,hmul,mul_comm]
  rw [hw]
  dsimp [z]; rw [add_comm,sub_add_cancel]

#print axioms shift_residue
#print axioms orbit_full
end LooseShiftOrbit
