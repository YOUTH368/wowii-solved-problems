/- SPDX-License-Identifier: MIT -/
import CompositeColoredGrid
import CompositeOddPairPrimitives

namespace CompositeColoredTransport
open Finset EPGOrbit EPGGeneral CompositeColoredGrid CompositeOddGridCoordinates
abbrev V (k : ℕ) := ZMod (k+1)

def actualDir (k A d b : ℕ) (flag : Bool) : V k := if flag then (b:ℕ) else (A*d:ℕ)

def actualTag (k A m d b : ℕ) (e : Tag A m) : Sym2 (V k) :=
  orbitEdge (actualDir k A d b e.1) (generalCoord (k+1) A m d b e.2)

theorem actual_tag_incidence (k A m d b : ℕ) (hn : k+1=A*m) (c : Fin m)
    (hc : d*c.val ≡ b [MOD m]) (e : Tag A m) :
    Sym2.map (generalCoord (k+1) A m d b) (edgeRep c e)=actualTag k A m d b e := by
  rcases e with ⟨flag,r,j⟩
  unfold edgeRep actualTag orbitEdge actualDir
  rw [Sym2.map_mk]
  cases flag
  · rw [step_column]
    simp only [Bool.false_eq_true,if_false]
    exact congrArg (fun v => s((generalCoord (k+1) A m d b (r,j)),v))
      (general_vertical_edge (k+1) A m d b hn (Nat.zero_lt_of_lt j.isLt) r j)
  · by_cases h : r.val+1 < A
    · rw [step_row c (r,j) h]
      exact congrArg (fun v => s((generalCoord (k+1) A m d b (r,j)),v))
        (general_horizontal_edge (k+1) A m d b r j h)
    · have he : r.val+1=A := by have := r.isLt; omega
      rw [step_wrap c (r,j) he]
      exact congrArg (fun v => s((generalCoord (k+1) A m d b (r,j)),v))
        (general_wrap_edge (k+1) A m d b hn (Nat.zero_lt_of_lt r.isLt)
          (Nat.zero_lt_of_lt j.isLt) r j c he hc)

theorem actualTag_injective (k A m d b : ℕ) (hn : k+1=A*m) (hA : 0 < A)
    (hd:m.Coprime d) (hb:A.Coprime b)
    (haa : ((A*d:ℕ):V k) ≠ -((A*d:ℕ):V k)) (hbb : (b:V k) ≠ -(b:V k))
    (hab : ((A*d:ℕ):V k) ≠ (b:V k)) (han : ((A*d:ℕ):V k) ≠ -(b:V k)) :
    Function.Injective (actualTag k A m d b) := by
  intro e f he
  rcases e with ⟨u,p⟩; rcases f with ⟨v,q⟩
  have h := (orbitEdge_eq_iff _ _ _ _).mp he
  rcases h with h|h
  · have hpq := generalCoord_injective (k+1) A m d b hn hA hd hb h.1
    have huv : u=v := by
      have he' := h.2
      change actualDir k A d b u=actualDir k A d b v at he'
      cases u <;> cases v
      · rfl
      · exact (hab he').elim
      · exact (hab he'.symm).elim
      · rfl
    exact Prod.ext huv hpq
  · exfalso
    have he' := h.2
    change actualDir k A d b u= -actualDir k A d b v at he'
    have hbn : (b:V k) ≠ -((A*d:ℕ):V k) := by
      intro hh; apply han
      rw [hh,neg_neg]
    cases u <;> cases v
    · exact haa he'
    · exact han he'
    · exact hbn he'
    · exact hbb he'

theorem actualTag_cover (k A m d b : ℕ) (hn:k+1=A*m) (hA:0 < A)
    (hd:m.Coprime d) (hb:A.Coprime b) :
    (univ : Finset (Tag A m)).image (actualTag k A m d b)=edgeCover ({((A*d:ℕ):V k),(b:V k)}:Finset (V k)) := by
  classical
  have hbij := generalCoord_bijective (k+1) A m d b (by omega) hn hA hd hb
  ext e
  simp only [mem_image,mem_univ,true_and,edgeCover,mem_biUnion,mem_insert,mem_singleton,edgeOrbit]
  constructor
  · rintro ⟨⟨flag,p⟩,rfl⟩
    cases flag
    · exact ⟨(A*d:ℕ),Or.inl rfl,⟨_,rfl⟩⟩
    · exact ⟨(b:ℕ),Or.inr rfl,⟨_,rfl⟩⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨x,rfl⟩ := he
    obtain ⟨p,rfl⟩ := hbij.surjective x
    rcases ha with rfl|rfl
    · exact ⟨(false,p),rfl⟩
    · exact ⟨(true,p),rfl⟩

def posIndex (k A m : ℕ) (hn:k+1=A*m) (z:V k) : Fin (A*m) :=
  ⟨z.val,hn ▸ z.val_lt⟩

theorem posIndex_bijective (k A m : ℕ) (hn:k+1=A*m) : Function.Bijective (posIndex k A m hn) := by
  constructor
  · intro x y he
    apply ZMod.val_injective
    exact congrArg (fun i : Fin (A*m) => i.val) he
  · intro i
    refine ⟨(i.val:V k),Fin.ext ?_⟩
    change ((i.val:ℕ):V k).val=i.val
    apply ZMod.val_natCast_of_lt
    rw [hn]
    exact i.isLt

theorem posIndex_next (k A m : ℕ) (hn:k+1=A*m) (z:V k) :
    posIndex k A m hn (z+1)=nextIndex (posIndex k A m hn z) := by
  apply Fin.ext
  change (z+1).val=(z.val+1)%(A*m)
  rw [←hn]
  have hz : z+1=((z.val+1:ℕ):V k) := by simp
  rw [hz,ZMod.val_natCast]

def cycleActual (k A m d b : ℕ) (hn:k+1=A*m) {c:Fin m} (C:GridCycle A m c) (z:V k) : V k :=
  generalCoord (k+1) A m d b (C.vertices (posIndex k A m hn z))

theorem cycleActual_bijective (k A m d b : ℕ) (hn:k+1=A*m) (hA:0 < A)
    (hd:m.Coprime d) (hb:A.Coprime b) {c:Fin m} (C:GridCycle A m c) :
    Function.Bijective (cycleActual k A m d b hn C) := by
  exact (generalCoord_bijective (k+1) A m d b (by omega) hn hA hd hb).comp
    (C.vertices_bijective.comp (posIndex_bijective k A m hn))

theorem cycleActual_tag (k A m d b : ℕ) (hn:k+1=A*m) {c:Fin m}
    (hc:d*c.val ≡ b [MOD m]) (C:GridCycle A m c) (z:V k) :
    actualTag k A m d b (C.tags (posIndex k A m hn z)) =
      s(cycleActual k A m d b hn C z,cycleActual k A m d b hn C (z+1)) := by
  rw [←actual_tag_incidence k A m d b hn c hc,C.incidence,Sym2.map_mk]
  unfold cycleActual
  rw [posIndex_next]

theorem cycleActual_cover (k A m d b : ℕ) (hn:k+1=A*m) {c:Fin m}
    (hc:d*c.val ≡ b [MOD m]) (C:GridCycle A m c) :
    cyclicOrderCover (cycleActual k A m d b hn C)=
      (univ : Finset (Fin (A*m))).image (fun i=>actualTag k A m d b (C.tags i)) := by
  classical
  ext e
  simp only [cyclicOrderCover,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨posIndex k A m hn z,cycleActual_tag k A m d b hn hc C z⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨z,rfl⟩ := (posIndex_bijective k A m hn).surjective i
    exact ⟨z,(cycleActual_tag k A m d b hn hc C z).symm⟩

/-- Transport an exact tagged decomposition to the two actual orbit
edge sets, assuming that the real signed directions are distinct. -/
theorem colored_pair_actual (k A m d b : ℕ) (hn:k+1=A*m) (hA:0 < A)
    (hd:m.Coprime d) (hb:A.Coprime b) (c:Fin m) (hc:d*c.val ≡ b [MOD m])
    (haa:((A*d:ℕ):V k) ≠ -((A*d:ℕ):V k)) (hbb:(b:V k) ≠ -(b:V k))
    (hab:((A*d:ℕ):V k) ≠ (b:V k)) (han:((A*d:ℕ):V k) ≠ -(b:V k))
    (P:ColoredPair A m c) : CompositeOddPairPrimitives.PairDecomp k (A*d:ℕ) (b:ℕ) := by
  classical
  let f:=cycleActual k A m d b hn P.first
  let g:=cycleActual k A m d b hn P.second
  refine ⟨f,g,cycleActual_bijective k A m d b hn hA hd hb P.first,
    cycleActual_bijective k A m d b hn hA hd hb P.second,?_,?_⟩
  · apply disjoint_left.mpr
    intro e h1 h2
    change e∈cyclicOrderCover (cycleActual k A m d b hn P.first) at h1
    change e∈cyclicOrderCover (cycleActual k A m d b hn P.second) at h2
    rw [cycleActual_cover k A m d b hn hc] at h1 h2
    obtain ⟨i,_,hi⟩ := mem_image.mp h1
    obtain ⟨j,_,hj⟩ := mem_image.mp h2
    exact P.disjoint i j (actualTag_injective k A m d b hn hA hd hb haa hbb hab han (hi.trans hj.symm))
  · change cyclicOrderCover (cycleActual k A m d b hn P.first) ∪
      cyclicOrderCover (cycleActual k A m d b hn P.second)=_
    rw [cycleActual_cover k A m d b hn hc,cycleActual_cover k A m d b hn hc,←actualTag_cover k A m d b hn hA hd hb]
    ext e
    simp only [mem_union,mem_image,mem_univ,true_and]
    constructor
    · rintro (⟨i,he⟩|⟨i,he⟩)
      · exact ⟨P.first.tags i,he⟩
      · exact ⟨P.second.tags i,he⟩
    · rintro ⟨t,rfl⟩
      rcases P.cover t with ⟨i,hi⟩|⟨i,hi⟩
      · exact Or.inl ⟨i,by rw [hi]⟩
      · exact Or.inr ⟨i,by rw [hi]⟩

#print axioms actual_tag_incidence
#print axioms actualTag_injective
#print axioms actualTag_cover
#print axioms posIndex_bijective
#print axioms posIndex_next
#print axioms cycleActual_bijective
#print axioms cycleActual_tag
#print axioms cycleActual_cover
#print axioms colored_pair_actual
end CompositeColoredTransport
