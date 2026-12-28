/- SPDX-License-Identifier: MIT -/
import CommonGridCoordinates
import GridLabelRect
import PortConnectivity
namespace GridOrbitTransport
open Finset Relation GridLabelRect CommonGridCoordinates LabelledSwitch RectangleIncidence
variable {d L:ℕ} [NeZero L]

abbrev G (d L:ℕ) := ZMod (d*L)
def delta (d L a b c:ℕ) (i:Fin 3) : G d L := if i=0 then a else if i=1 then d*b else d*c

def origin (a:ℕ) (z:G d L) (e:E d L) : G d L := point d L a z e.2
def edgeMap (a b c:ℕ) (z:G d L) (e:E d L) : Sym2 (G d L) :=
  Sym2.map (point d L a z) (endpoint (a:ZMod L) (b:ZMod L) (c:ZMod L) e)

omit [NeZero L] in
theorem edgeMap_eq (a b c:ℕ) (hL:0<L) (z:G d L) (e:E d L) :
    edgeMap a b c z e=s(origin a z e,origin a z e+delta d L a b c e.1) := by
  rcases e with ⟨q,i,r⟩
  unfold edgeMap endpoint origin delta
  by_cases h:q=0
  · rw [if_pos h,if_pos h]
    split
    · rename_i hi
      simp only [Sym2.map_mk]
      rw [point_horizontal d L a z i ⟨i.val+1,hi⟩ rfl r]
    · rename_i hi
      simp only [Sym2.map_mk]
      change ¬i.val+1<d at hi
      rw [point_wrap d L a hL z i ⟨0,by have:=i.isLt;omega⟩ (by have:=i.isLt;omega) rfl r]
  · rw [if_neg h,if_neg h]
    by_cases h':q=1
    · rw [if_pos h',if_pos h']
      simp only [Sym2.map_mk]
      rw [point_vertical d L a b hL,Nat.cast_mul]
    · rw [if_neg h',if_neg h']
      simp only [Sym2.map_mk]
      rw [point_vertical d L a c hL,Nat.cast_mul]

omit [NeZero L] in
theorem edgeMap_inj (a b c:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (hinj:Function.Injective (delta d L a b c))
    (hno:∀i j:Fin 3,delta d L a b c i≠-delta d L a b c j) :
    Function.Injective (edgeMap (d:=d) (L:=L) a b c z) := by
  intro e f he
  rw [edgeMap_eq a b c hL,edgeMap_eq a b c hL] at he
  rcases (Sym2.mk_eq_mk_iff (p:=(origin a z e,origin a z e+delta d L a b c e.1))
      (q:=(origin a z f,origin a z f+delta d L a b c f.1))).mp he with h|h
  · have ho : origin a z e=origin a z f:=congrArg Prod.fst h
    have hh : origin a z e+delta d L a b c e.1=origin a z f+delta d L a b c f.1:=congrArg Prod.snd h
    rw [ho] at hh
    exact Prod.ext (hinj (add_left_cancel hh)) (point_injective d L a hd hL ha z ho)
  · have h0:origin a z e=origin a z f+delta d L a b c f.1:=congrArg Prod.fst h
    have h1:origin a z e+delta d L a b c e.1=origin a z f:=congrArg Prod.snd h
    exact (hno e.1 f.1 (by rw [eq_neg_iff_add_eq_zero];linear_combination h1-h0)).elim

omit [NeZero L] in
theorem edgeMap_loopless (a b c:ℕ) (hL:0<L) (z:G d L)
    (hn:∀i:Fin 3,delta d L a b c i≠0) (e:E d L) (v:G d L) :
    edgeMap a b c z e≠s(v,v) := by
  intro he
  rw [edgeMap_eq a b c hL] at he
  rcases (Sym2.mk_eq_mk_iff (p:=(origin a z e,origin a z e+delta d L a b c e.1)) (q:=(v,v))).mp he with h|h <;>
    have h0:origin a z e=v:=congrArg Prod.fst h <;>
    have h1:origin a z e+delta d L a b c e.1=v:=congrArg Prod.snd h <;>
    exact hn e.1 (add_left_cancel (h1.trans h0.symm |>.trans (add_zero _).symm))

omit [NeZero L] in
theorem image_incident (a b c:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (hinj:Function.Injective (edgeMap (d:=d) (L:=L) a b c z))
    (A:Finset (E d L)) (v:GridLabelRect.V d L) :
    ((A.image (edgeMap a b c z)).filter fun e=>point d L a z v∈e).card=
      incident (ends (a:ZMod L) (b:ZMod L) (c:ZMod L)) A v := by
  have hpoint:=point_injective d L a hd hL ha z
  have he : (A.image (edgeMap a b c z)).filter (fun e=>point d L a z v∈e)=
      (A.filter fun e=>ends (a:ZMod L) (b:ZMod L) (c:ZMod L) e v=true).image (edgeMap a b c z) := by
    ext e
    constructor
    · intro he
      obtain ⟨hx,hm⟩:=mem_filter.mp he
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
      refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,rfl⟩
      simpa [edgeMap,ends,endBool,Sym2.mem_map, hpoint.eq_iff] using hm
    · intro he
      obtain ⟨q,hq,rfl⟩:=mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨q,(mem_filter.mp hq).1,rfl⟩,
        by simpa [edgeMap,ends,endBool,Sym2.mem_map,hpoint.eq_iff] using (mem_filter.mp hq).2⟩
  rw [he,card_image_of_injective _ hinj]
  rfl

def EdgeRel (a b c:ℕ) (A:Finset (E d L)) (x y:GridLabelRect.V d L) : Prop :=
  ∃e∈A,endpoint (a:ZMod L) (b:ZMod L) (c:ZMod L) e=s(x,y)

omit [NeZero L] in
theorem connected_image (a b c:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (A:Finset (E d L)) (hc:∀x y,EqvGen (EdgeRel a b c A) x y) :
    ∀u v:G d L,EqvGen (fun x y=>s(x,y)∈A.image (edgeMap a b c z)) u v := by
  intro u v
  obtain ⟨x,rfl⟩:=(point_bijective d L a hd hL ha z).2 u
  obtain ⟨y,rfl⟩:=(point_bijective d L a hd hL ha z).2 v
  have hh:=hc x y
  induction hh with
  | rel x y h =>
    obtain ⟨e,he,hm⟩:=h
    exact EqvGen.rel _ _ (mem_image.mpr ⟨e,he,by rw [edgeMap,hm,Sym2.map_mk]⟩)
  | refl x => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

#print axioms edgeMap_eq
#print axioms edgeMap_inj
#print axioms image_incident
#print axioms connected_image
end GridOrbitTransport
