/- SPDX-License-Identifier: MIT -/
import GridOrbitTransport
import GridThreeExchange
import VerticalActualLift
import TwoRegularCover
import ThreeRectangleTransport
namespace GridKeyedAssembly
open Finset Relation GridLabelRect GridLabelLegality GridThreeExchange GridOrbitTransport
open EPGGeneral EPGOrbit CompositePairCycles ThreeRectangleTransport
variable {d L:ℕ} [NeZero L]
abbrev W (k:ℕ) := ZMod (4*k+1)

def toActual (k:ℕ) (h:d*L=4*k+1) (a b c:ℕ) (z:G d L) (e:E d L) : Sym2 (W k) :=
  Sym2.map (ZMod.ringEquivCongr h) (edgeMap a b c z e)

def keyOrigin (k:ℕ) (h:d*L=4*k+1) (a:ℕ) (z:G d L) (e:E d L) : W k :=
  ZMod.ringEquivCongr h (origin a z e)

def actDir (k d a b c:ℕ) (i:Fin 3) : W k := if i=0 then a else if i=1 then d*b else d*c

omit [NeZero L] in
theorem toActual_eq (k:ℕ) (hn:d*L=4*k+1) (a b c:ℕ) (hL:0<L) (z:G d L) (e:E d L) :
    toActual k hn a b c z e=orbitEdge (actDir k d a b c e.1) (keyOrigin k hn a z e) := by
  rw [toActual,edgeMap_eq a b c hL,Sym2.map_mk,map_add]
  unfold orbitEdge keyOrigin delta actDir
  by_cases h:e.1=0
  · simp [h]
  · by_cases h':e.1=1 <;> simp [h,h']

omit [NeZero L] in
theorem actual_inj (k:ℕ) (hn:d*L=4*k+1) (a b c:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j) :
    Function.Injective (toActual k hn a b c z) := by
  intro e f he
  have hdir:∀i:Fin 3,ZMod.ringEquivCongr hn (delta d L a b c i)=actDir k d a b c i:=by
    intro i;unfold delta actDir
    by_cases h:i=0
    · simp [h]
    · by_cases h':i=1 <;> simp [h,h']
  have hI:Function.Injective (delta d L a b c):=fun i j hh=>hinj (by rw [←hdir,←hdir,hh])
  have hN:∀i j,delta d L a b c i≠-delta d L a b c j:=by
    intro i j hh
    exact hno i j (by rw [←hdir,←hdir,hh,map_neg])
  have hmap : Function.Injective (Sym2.map (ZMod.ringEquivCongr hn)) :=
    Sym2.map.injective (ZMod.ringEquivCongr hn).injective
  exact edgeMap_inj a b c hd hL ha z hI hN (hmap he)

theorem image_disjoint_of_inj {α β:Type*} [DecidableEq α] [DecidableEq β] (f:α→β)
    (hf:Function.Injective f) (A B:Finset α) (h:Disjoint A B) : Disjoint (A.image f) (B.image f) := by
  apply disjoint_left.mpr
  intro e he hf'
  obtain ⟨a,ha,hea⟩:=mem_image.mp he
  obtain ⟨b,hb,heb⟩:=mem_image.mp hf'
  exact disjoint_left.mp h ha (hf (hea.trans heb.symm) ▸ hb)

theorem cover_all (k:ℕ) (hn:d*L=4*k+1) (a b c:ℕ) (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L) :
    (univ:Finset (E d L)).image (toActual k hn a b c z)=edgeCover {(a:W k),((d*b:ℕ):W k),((d*c:ℕ):W k)} := by
  ext e
  constructor
  · intro he
    obtain ⟨q,_,rfl⟩:=mem_image.mp he
    rw [toActual_eq k hn a b c hL]
    have hd':actDir k d a b c q.1∈({(a:W k),((d*b:ℕ):W k),((d*c:ℕ):W k)}:Finset (W k)):=by
      by_cases h:q.1=0
      · rw [actDir,if_pos h]
        exact mem_insert_self _ _
      · by_cases h':q.1=1
        · rw [actDir,if_neg h,if_pos h']
          rw [←Nat.cast_mul]
          exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [actDir,if_neg h,if_neg h']
          rw [←Nat.cast_mul]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact mem_biUnion.mpr ⟨_,hd',mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  · intro he
    obtain ⟨s,hs,he⟩:=mem_biUnion.mp he
    obtain ⟨x,_,rfl⟩:=mem_image.mp he
    obtain ⟨v,hv⟩:=((ZMod.ringEquivCongr hn).surjective.comp (CommonGridCoordinates.point_bijective d L a hd hL ha z).2) x
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact mem_image.mpr ⟨(0,v),mem_univ _,by rw [toActual_eq k hn a b c hL];simpa [actDir,keyOrigin,origin] using congrArg (orbitEdge (a:W k)) hv⟩
    · exact mem_image.mpr ⟨(1,v),mem_univ _,by rw [toActual_eq k hn a b c hL];simpa [actDir,keyOrigin,origin] using congrArg (orbitEdge ((d*b:ℕ):W k)) hv⟩
    · exact mem_image.mpr ⟨(2,v),mem_univ _,by rw [toActual_eq k hn a b c hL];simpa [actDir,keyOrigin,origin] using congrArg (orbitEdge ((d*c:ℕ):W k)) hv⟩

omit [NeZero L] in
theorem factor_cycle (k:ℕ) (hk:0<k) (hn:d*L=4*k+1) (a b c:ℕ)
    (hd:0<d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (hinj:Function.Injective (toActual k hn a b c z))
    (hpos:∀i:Fin 3,actDir k d a b c i≠0)
    (F:Finset (E d L)) (hdeg:∀v,LabelledSwitch.incident (ends (a:ZMod L) (b:ZMod L) (c:ZMod L)) F v=2)
    (hc:∀x y,EqvGen (VerticalActualLift.Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) F) x y) :
    ∃A:W k→W k,Function.Bijective A ∧ cyclicOrderCover A=F.image (toActual k hn a b c z) := by
  apply TwoRegularCover.actual_two_regular_cover k hk _
  · intro v hv
    obtain ⟨e,he,heq⟩:=mem_image.mp hv
    rw [toActual_eq k hn a b c hL] at heq
    rcases (Sym2.mk_eq_mk_iff (p:=(keyOrigin k hn a z e,keyOrigin k hn a z e+actDir k d a b c e.1)) (q:=(v,v))).mp heq with he|he <;>
      have h0:keyOrigin k hn a z e=v:=congrArg Prod.fst he <;>
      have h1:keyOrigin k hn a z e+actDir k d a b c e.1=v:=congrArg Prod.snd he <;>
      exact hpos e.1 (add_left_cancel (h1.trans h0.symm |>.trans (add_zero _).symm))
  · intro w
    obtain ⟨v,rfl⟩:=((ZMod.ringEquivCongr hn).surjective.comp (CommonGridCoordinates.point_bijective d L a hd hL ha z).2) w
    let f:=fun v:GridLabelRect.V d L=>ZMod.ringEquivCongr hn (CommonGridCoordinates.point d L a z v)
    have hf:Function.Injective f:=(ZMod.ringEquivCongr hn).injective.comp (CommonGridCoordinates.point_injective d L a hd hL ha z)
    have he : ((F.image (toActual k hn a b c z)).filter fun e=>f v∈e)=
      (F.filter fun e=>ends (a:ZMod L) (b:ZMod L) (c:ZMod L) e v=true).image (toActual k hn a b c z) := by
      ext e
      constructor
      · intro he
        obtain ⟨hx,hm⟩:=mem_filter.mp he
        obtain ⟨q,hq,rfl⟩:=mem_image.mp hx
        refine mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,rfl⟩
        simp only [toActual,edgeMap,Sym2.map_map] at hm
        change f v ∈ Sym2.map f (endpoint (a:ZMod L) (b:ZMod L) (c:ZMod L) q) at hm
        obtain ⟨r,hr,heq⟩:=Sym2.mem_map.mp hm
        have hv:=hf heq
        simp only [ends,RectangleIncidence.endBool,decide_eq_true_eq]
        exact hv ▸ hr
      · intro he
        obtain ⟨q,hq,rfl⟩:=mem_image.mp he
        refine mem_filter.mpr ⟨mem_image.mpr ⟨q,(mem_filter.mp hq).1,rfl⟩,?_⟩
        have hm: v∈endpoint (a:ZMod L) (b:ZMod L) (c:ZMod L) q := by simpa only [ends,RectangleIncidence.endBool,decide_eq_true_eq] using (mem_filter.mp hq).2
        rw [toActual,edgeMap,Sym2.map_map]
        exact Sym2.mem_map.mpr ⟨v,hm,rfl⟩
    change ((F.image (toActual k hn a b c z)).filter fun e=>f v∈e).card=2
    rw [he,card_image_of_injective _ hinj]
    exact hdeg v
  · intro u v
    obtain ⟨x,rfl⟩:=((ZMod.ringEquivCongr hn).surjective.comp (CommonGridCoordinates.point_bijective d L a hd hL ha z).2) u
    obtain ⟨y,rfl⟩:=((ZMod.ringEquivCongr hn).surjective.comp (CommonGridCoordinates.point_bijective d L a hd hL ha z).2) v
    have hp:=hc x y
    induction hp with
    | rel x y h =>
      obtain ⟨e,he,hm⟩:=h
      exact EqvGen.rel _ _ (mem_image.mpr ⟨e,he,by rw [toActual,edgeMap,hm,Sym2.map_mk,Sym2.map_mk];rfl⟩)
    | refl x => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y w _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem keyed_from_grid (k:ℕ) (hk:0<k) (hn:d*L=4*k+1) (a b c:ℕ)
    (hd:3≤d) (hL:0<L) (ha:d.Coprime a) (z:G d L)
    (hinj:Function.Injective (actDir k d a b c)) (hno:∀i j,actDir k d a b c i≠-actDir k d a b c j)
    (hb:(b:ZMod L)≠0) (hc:(c:ZMod L)≠0)
    (K:CutSystem L) (hm:Matching (b:ZMod L) (c:ZMod L) K) (hdis:DisjointCuts K)
    (hH:∀x y:GridLabelRect.V d L,EqvGen (VerticalActualLift.Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (HF (b:ZMod L) (c:ZMod L) K)) x y)
    (hB:∀x y:GridLabelRect.V d L,EqvGen (VerticalActualLift.Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (BF (b:ZMod L) (c:ZMod L) K)) x y)
    (hC:∀x y:GridLabelRect.V d L,EqvGen (VerticalActualLift.Rel (a:ZMod L) (b:ZMod L) (c:ZMod L) (CF (b:ZMod L) (c:ZMod L) K)) x y)
    (e0 e1 e2:E d L) (he0:e0.1=0) (he1:e1.1=1) (he2:e2.1=2)
    (hm0:e0∈HF (b:ZMod L) (c:ZMod L) K) (hm1:e1∈BF (b:ZMod L) (c:ZMod L) K) (hm2:e2∈CF (b:ZMod L) (c:ZMod L) K) :
    KeyedTriple k (a:W k) ((d*b:ℕ):W k) ((d*c:ℕ):W k)
      (keyOrigin k hn a z e0) (keyOrigin k hn a z e1) (keyOrigin k hn a z e2) := by
  have hI:=actual_inj k hn a b c (by omega) hL ha z hinj hno
  have hpos:∀i:Fin 3,actDir k d a b c i≠0:=by
    intro i h
    exact hno i i (by rw [h,neg_zero])
  obtain ⟨hHB,hHC,hBC,hcov,hHd,hBd,hCd⟩:=exchange_all (a:ZMod L) (b:ZMod L) (c:ZMod L) hb hc K hm hdis hd
  obtain ⟨A,hA,hAc⟩:=factor_cycle k hk hn a b c (by omega) hL ha z hI hpos _ hHd hH
  obtain ⟨D,hD,hDc⟩:=factor_cycle k hk hn a b c (by omega) hL ha z hI hpos _ hBd hB
  obtain ⟨E',hE,hEc⟩:=factor_cycle k hk hn a b c (by omega) hL ha z hI hpos _ hCd hC
  refine ⟨A,D,E',hA,hD,hE,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hAc,hDc];exact image_disjoint_of_inj _ hI _ _ hHB
  · rw [hAc,hEc];exact image_disjoint_of_inj _ hI _ _ hHC
  · rw [hDc,hEc];exact image_disjoint_of_inj _ hI _ _ hBC
  · rw [hAc,hDc,hEc,←image_union,←image_union,hcov,cover_all k hn a b c (by omega) hL ha z]
  · rw [hAc]
    exact mem_image.mpr ⟨e0,hm0,by rw [toActual_eq k hn a b c hL];simp [actDir,he0]⟩
  · rw [hDc]
    exact mem_image.mpr ⟨e1,hm1,by rw [toActual_eq k hn a b c hL];simp [actDir,he1]⟩
  · rw [hEc]
    exact mem_image.mpr ⟨e2,hm2,by rw [toActual_eq k hn a b c hL];simp [actDir,he2]⟩

#print axioms toActual_eq
#print axioms actual_inj
#print axioms cover_all
#print axioms factor_cycle
#print axioms keyed_from_grid
end GridKeyedAssembly
