/- SPDX-License-Identifier: MIT -/
import SortedCutOrder
import Mathlib.Data.Finset.Sort
namespace SeparatedStarts
open Finset SortedCutOrder VerticalGrid
variable {L:ℕ}

def rankIndex (s:Finset (Fin L)) (i:Fin (2*s.card)) : Fin s.card :=
  ⟨i.val/2,by have:=i.isLt;omega⟩

def positions (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L) (i:Fin (2*s.card)) : Fin L :=
  ⟨(s.orderEmbOfFin rfl (rankIndex s i)).val+i.val%2,by
    have hh:=hb _ (orderEmbOfFin_mem s rfl (rankIndex s i))
    omega⟩

theorem positions_strict (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L)
    (hsep:∀x∈s,∀y∈s,x<y→x.val+1<y.val) :
    StrictMono (positions s hb) := by
  intro i j hij
  change i.val<j.val at hij
  let x:=s.orderEmbOfFin rfl (rankIndex s i)
  let y:=s.orderEmbOfFin rfl (rankIndex s j)
  change x.val+i.val%2<y.val+j.val%2
  by_cases h:i.val/2=j.val/2
  · have hr:rankIndex s i=rankIndex s j:=Fin.ext h
    have he:x=y:=congrArg (s.orderEmbOfFin rfl) hr
    rw [he]
    omega
  · have hr:rankIndex s i<rankIndex s j:=by change i.val/2<j.val/2;omega
    have hxy:x<y:=(s.orderEmbOfFin rfl).strictMono hr
    have hx:x∈s:=orderEmbOfFin_mem s rfl _
    have hy:y∈s:=orderEmbOfFin_mem s rfl _
    have hgap:=hsep x hx y hy hxy
    omega

theorem even_positions (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L) [NeZero s.card] (j:ZMod s.card) :
    (positions s hb (evenIndex j)).val=(s.orderEmbOfFin rfl ⟨j.val,j.val_lt⟩).val := by
  have hr:rankIndex s (evenIndex j)=⟨j.val,j.val_lt⟩:=Fin.ext (by change (2*j.val)/2=j.val;omega)
  have hm:(evenIndex j).val%2=0:=by change (2*j.val)%2=0;omega
  simp [positions,hr,hm]

theorem odd_positions (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L) [NeZero s.card] (j:ZMod s.card) :
    (positions s hb (oddIndex j)).val=(s.orderEmbOfFin rfl ⟨j.val,j.val_lt⟩).val+1 := by
  have hr:rankIndex s (oddIndex j)=⟨j.val,j.val_lt⟩:=Fin.ext (by change (2*j.val+1)/2=j.val;omega)
  have hm:(oddIndex j).val%2=1:=by change (2*j.val+1)%2=1;omega
  simp [positions,hr,hm]

def cuts (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L)
    (hsep:∀x∈s,∀y∈s,x<y→x.val+1<y.val) [NeZero s.card] : Cuts L s.card :=
  SortedCutOrder.cuts (positions s hb) (positions_strict s hb hsep)

theorem C0_eq (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L)
    (hsep:∀x∈s,∀y∈s,x<y→x.val+1<y.val) [NeZero s.card] :
    C0 (cuts s hb hsep)=s.image (fun i:Fin L=>(i.val:ZMod L)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    refine mem_image.mpr ⟨s.orderEmbOfFin rfl ⟨j.val,j.val_lt⟩,orderEmbOfFin_mem _ _ _,?_⟩
    change (_:ZMod L)=((positions s hb (evenIndex j)).val:ZMod L)
    rw [even_positions]
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hh:i∈univ.map (s.orderEmbOfFin rfl).toEmbedding:=by rw [map_orderEmbOfFin_univ];exact hi
    obtain ⟨j,_,hj⟩:=mem_map.mp hh
    let r:ZMod s.card:=j.val
    have hr:r.val=j.val:=ZMod.val_natCast_of_lt j.isLt
    refine mem_image.mpr ⟨r,mem_univ _,?_⟩
    change ((positions s hb (evenIndex r)).val:ZMod L)=i.val
    rw [even_positions]
    have he:(⟨r.val,r.val_lt⟩:Fin s.card)=j:=Fin.ext hr
    rw [he]
    exact congrArg (fun i:Fin L=>(i.val:ZMod L)) hj

theorem C1_eq (s:Finset (Fin L)) (hb:∀x∈s,x.val+1<L)
    (hsep:∀x∈s,∀y∈s,x<y→x.val+1<y.val) [NeZero s.card] :
    C1 (cuts s hb hsep)=s.image (fun i:Fin L=>((i.val+1:ℕ):ZMod L)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    refine mem_image.mpr ⟨s.orderEmbOfFin rfl ⟨j.val,j.val_lt⟩,orderEmbOfFin_mem _ _ _,?_⟩
    change (_:ZMod L)=((positions s hb (oddIndex j)).val:ZMod L)
    rw [odd_positions]
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hh:i∈univ.map (s.orderEmbOfFin rfl).toEmbedding:=by rw [map_orderEmbOfFin_univ];exact hi
    obtain ⟨j,_,hj⟩:=mem_map.mp hh
    let r:ZMod s.card:=j.val
    have hr:r.val=j.val:=ZMod.val_natCast_of_lt j.isLt
    refine mem_image.mpr ⟨r,mem_univ _,?_⟩
    change ((positions s hb (oddIndex r)).val:ZMod L)=((i.val+1:ℕ):ZMod L)
    rw [odd_positions]
    have he:(⟨r.val,r.val_lt⟩:Fin s.card)=j:=Fin.ext hr
    rw [he]
    exact congrArg (fun i:Fin L=>((i.val+1:ℕ):ZMod L)) hj

#print axioms positions_strict
#print axioms C0_eq
#print axioms C1_eq
end SeparatedStarts
