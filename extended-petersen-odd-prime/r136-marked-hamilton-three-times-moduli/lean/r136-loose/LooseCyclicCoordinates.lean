/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
namespace LooseCyclicCoordinates
open Finset

def rho {g L:ℕ} (h:g∣L) : ZMod L→+ ZMod g := (ZMod.castHom h (ZMod g)).toAddMonoidHom

theorem rho_nat {g L:ℕ} (h:g∣L) (a:ℕ) : rho h (a:ZMod L)=(a:ZMod g) := by
  exact map_natCast (ZMod.castHom h (ZMod g)) a

theorem fibers {g L:ℕ} [NeZero g] [NeZero L] (h:g∣L) (hlarge:3*g≤L) (q:ZMod g) :
    ∃F:Finset (ZMod L),3≤F.card ∧ ∀x∈F,rho h x=q := by
  let f:Fin 3→ZMod L:=fun i=>(q.val+i.val*g:ℕ)
  have hf:Function.Injective f:=by
    intro i j hij
    have hi:q.val+i.val*g<L:=by
      have hq:=ZMod.val_lt q
      have :=i.isLt
      have hmul:i.val*g≤2*g:=Nat.mul_le_mul_right _ (by omega)
      omega
    have hj:q.val+j.val*g<L:=by
      have hq:=ZMod.val_lt q
      have :=j.isLt
      have hmul:j.val*g≤2*g:=Nat.mul_le_mul_right _ (by omega)
      omega
    have hh:=congrArg ZMod.val hij
    change ((q.val+i.val*g:ℕ):ZMod L).val=((q.val+j.val*g:ℕ):ZMod L).val at hh
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hh
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos g) (by omega))
  refine ⟨univ.image f,by rw [card_image_of_injective _ hf];simp,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩:=mem_image.mp hx
  change rho h ((q.val+i.val*g:ℕ):ZMod L)=q
  rw [rho_nat,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero,ZMod.natCast_zmod_val]

/-- Choose orientation of the C generator so its B-coordinate is between
one and half the odd residue modulus. -/
theorem normalized_coordinates {g L:ℕ} [NeZero g] (h:g∣L) (hg:g%2=1)
    (b c:ZMod L) (hb:IsUnit (rho h b)) (hc:rho h c≠0) :
    ∃e:ℕ→ZMod g,∃v:ℕ,∃cc:ZMod L,
      (cc=c∨cc=-c) ∧ 0<v ∧ 2*v<g ∧
      Set.InjOn e (Set.Iio g) ∧ (∀q:ZMod g,∃i<g,e i=q) ∧
      (∀i,e (i+1)=e i+rho h b) ∧ e 0+rho h cc=e v ∧ e v+rho h cc=e (2*v) := by
  obtain ⟨u,hu⟩:=hb
  let w:ZMod g:=rho h c*(u⁻¹:Units (ZMod g))
  have hw:w≠0:=by
    intro hw0
    have hmul:=congrArg (fun x:ZMod g=>x*(u:ZMod g)) hw0
    simp [w,mul_assoc] at hmul
    exact hc hmul
  have hw' : w*(rho h b)=rho h c:=by rw [←hu];simp [w,mul_assoc]
  let e:ℕ→ZMod g:=fun i=>(i:ZMod g)*rho h b
  have hinj:Set.InjOn e (Set.Iio g):=by
    intro i hi j hj he
    have hcst:=IsUnit.mul_right_cancel ⟨u,hu⟩ he
    have hval:=congrArg ZMod.val hcst
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hval
    exact hval
  have hsur:∀q:ZMod g,∃i<g,e i=q:=by
    intro q
    let y:=q*(u⁻¹:Units (ZMod g))
    refine ⟨y.val,ZMod.val_lt _,?_⟩
    dsimp [e]
    rw [ZMod.natCast_zmod_val,←hu]
    simp [y,mul_assoc]
  have hstep:∀i,e (i+1)=e i+rho h b:=by intro i; simp [e,add_mul]
  have hwpos:0<w.val:=by
    by_contra hn
    have hz:w.val=0:=by omega
    exact hw (ZMod.val_injective g (by simpa using hz))
  have hwlt:=ZMod.val_lt w
  by_cases hshort:2*w.val<g
  · let v:=w.val
    have he:e v=rho h c:=by simp [e,v,hw']
    refine ⟨e,v,c,Or.inl rfl,hwpos,hshort,hinj,hsur,hstep,?_,?_⟩
    · simp [e,he]
    · rw [←he]
      simp [e,two_mul,add_mul]
  · let v:=g-w.val
    have hvpos:0<v:=by dsimp [v];omega
    have hvlt:2*v<g:=by dsimp [v];omega
    let :NeZero w:=⟨hw⟩
    have hval:v=(-w).val:=by rw [ZMod.val_neg_of_ne_zero]
    have he:e v=-(rho h c):=by rw [hval];simp [e,hw']
    refine ⟨e,v,-c,Or.inr rfl,hvpos,hvlt,hinj,hsur,hstep,?_,?_⟩
    · rw [map_neg]
      change e 0+(-rho h c)=e v
      rw [he];simp [e]
    · rw [map_neg,←he]
      simp [e,two_mul,add_mul]

#print axioms fibers
#print axioms normalized_coordinates
end LooseCyclicCoordinates
