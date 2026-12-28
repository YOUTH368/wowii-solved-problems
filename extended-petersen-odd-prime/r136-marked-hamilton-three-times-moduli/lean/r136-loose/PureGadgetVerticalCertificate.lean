/- SPDX-License-Identifier: MIT -/
import PureGadgetCuts
import SeparatedStarts
import VerticalActualLift
namespace PureGadgetVerticalCertificate
open Finset PureGadgetCuts GridLabelRect GridLabelLegality VerticalActualLift VerticalGrid
variable {L:ℕ} [NeZero L]

def affine (base:ZMod L) (u:(ZMod L)ˣ) : Equiv.Perm (ZMod L) where
  toFun x:=base+x*(u:ZMod L)
  invFun y:=(y-base)*(u⁻¹:(ZMod L)ˣ)
  left_inv x:=by simp [mul_assoc]
  right_inv y:=by simp [mul_assoc]

omit [NeZero L] in
theorem affine_step (base:ZMod L) (u:(ZMod L)ˣ) (x:ZMod L) :
    affine base u (x+1)=affine base u x+(u:ZMod L) := by simp [affine,add_mul,add_assoc]

def coord (f:Equiv.Perm (ZMod L)) (r:ZMod L) : Fin L := ⟨(f.symm r).val,ZMod.val_lt _⟩

theorem coord_back (f:Equiv.Perm (ZMod L)) (r:ZMod L) :
    f ((coord f r).val:ZMod L)=r := by
  rw [coord,ZMod.natCast_zmod_val,Equiv.apply_symm_apply]

theorem certified {B C:ZMod L} (T:List (Tag L)) (hp:Pure B C T)
    (hG:LooseGridHorizontal.Good (gadgets T)) (b:Bool)
    (hu:IsUnit (step B C b)) (hn:∃f,(b,f)∈T) :
    ∃l:ℕ, ∃_hl:NeZero l, ∃D:Cuts L l,∃f:Equiv.Perm (ZMod L),
      (∀r,f (r+1)=f r+step B C b) ∧
      ∀p,cuts T p b=(pCuts D p).image f := by
  obtain ⟨u,hu⟩:=hu
  obtain ⟨f0,hf0⟩:=hn
  let f:=affine (f0 0) u
  have hstep:∀r,f (r+1)=f r+step B C b:=by intro r;rw [←hu];exact affine_step _ _ _
  have hbase:f 0=f0 0:=by simp [f,affine]
  let s:Finset (Fin L):=(cuts T false b).image (coord f)
  have hs_mem:∀i∈s,∃g,(b,g)∈T ∧ f (i.val:ZMod L)=g 0:=by
    intro i hi
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hi
    obtain ⟨g,hg,rfl⟩:=(mem_cuts _ _ _ _).mp hr
    exact ⟨g,hg,coord_back _ _⟩
  have hpos:0<s.card:=by
    apply card_pos.mpr
    exact ⟨coord f (f0 0),mem_image.mpr ⟨_,(mem_cuts _ _ _ _).mpr ⟨f0,hf0,rfl⟩,rfl⟩⟩
  have collision : ∀g h,(b,g)∈T→(b,h)∈T→g 1=h 0→False := by
    intro g h hg hh he
    by_cases hgh:g=h
    · subst h
      exact (by decide : (1:Fin 3)≠0) (hG.1 g (mem_gadget T b g hg) he)
    · have h1:g 1∈LooseTreeConnectivity.starts g:=mem_image.mpr ⟨1,mem_univ _,rfl⟩
      have h2:g 1∈LooseTreeConnectivity.starts h:=mem_image.mpr ⟨0,mem_univ _,he.symm⟩
      exact disjoint_left.mp (hG.2 g (mem_gadget T b g hg) h (mem_gadget T b h hh) hgh) h1 h2
  have hb:∀i∈s,i.val+1<L:=by
    intro i hi
    obtain ⟨g,hg,he⟩:=hs_mem i hi
    by_contra! h
    have hi':i.val+1=L:=by have:=i.isLt;omega
    have hcast:(i.val:ZMod L)+1=0:=by rw [←Nat.cast_one,←Nat.cast_add,hi',ZMod.natCast_self]
    have hh:f ((i.val:ZMod L)+1)=g 1:=by rw [hstep,he,←(hp b g hg).1]
    rw [hcast,hbase] at hh
    exact collision g f0 hg hf0 hh.symm
  have hsep:∀i∈s,∀j∈s,i<j→i.val+1<j.val:=by
    intro i hi j hj hij
    obtain ⟨g,hg,he⟩:=hs_mem i hi
    obtain ⟨h,hh,he'⟩:=hs_mem j hj
    by_contra! hle
    have hv:i.val+1=j.val:=by change i.val<j.val at hij;omega
    have hcast:(i.val:ZMod L)+1=j.val:=by rw [←Nat.cast_one,←Nat.cast_add,hv]
    have hrow:f ((i.val:ZMod L)+1)=g 1:=by rw [hstep,he,←(hp b g hg).1]
    rw [hcast,he'] at hrow
    exact collision g h hg hh hrow.symm
  let : NeZero s.card:=⟨by omega⟩
  let D:=SeparatedStarts.cuts s hb hsep
  refine ⟨s.card,inferInstance,D,f,hstep,?_⟩
  intro p
  cases p
  · change cuts T false b=(C0 D).image f
    rw [show C0 D=s.image (fun i:Fin L=>(i.val:ZMod L)) from SeparatedStarts.C0_eq s hb hsep,image_image]
    ext r
    constructor
    · intro hr
      exact mem_image.mpr ⟨coord f r,mem_image.mpr ⟨r,hr,rfl⟩,coord_back _ _⟩
    · intro hr
      obtain ⟨i,hi,he⟩:=mem_image.mp hr
      obtain ⟨g,hg,hf⟩:=hs_mem i hi
      rw [show r=g 0 from he.symm.trans hf]
      exact (mem_cuts _ _ _ _).mpr ⟨g,hg,rfl⟩
  · change cuts T true b=(C1 D).image f
    rw [show C1 D=s.image (fun i:Fin L=>((i.val+1:ℕ):ZMod L)) from SeparatedStarts.C1_eq s hb hsep,image_image]
    ext r
    constructor
    · intro hr
      obtain ⟨g,hg,rfl⟩:=(mem_cuts _ _ _ _).mp hr
      refine mem_image.mpr ⟨coord f (g 0),mem_image.mpr ⟨g 0,(mem_cuts _ _ _ _).mpr ⟨g,hg,rfl⟩,rfl⟩,?_⟩
      change f (((coord f (g 0)).val+1:ℕ):ZMod L)=g 1
      rw [Nat.cast_add,Nat.cast_one,hstep,coord_back,←(hp b g hg).1]
    · intro hr
      obtain ⟨i,hi,he⟩:=mem_image.mp hr
      obtain ⟨g,hg,hf⟩:=hs_mem i hi
      have hrow:f ((i.val+1:ℕ):ZMod L)=g 1:=by rw [Nat.cast_add,Nat.cast_one,hstep,hf,←(hp b g hg).1]
      rw [show r=g 1 from he.symm.trans hrow]
      exact (mem_cuts _ _ _ _).mpr ⟨g,hg,rfl⟩

#print axioms certified
end PureGadgetVerticalCertificate
