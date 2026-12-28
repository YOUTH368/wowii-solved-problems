/- SPDX-License-Identifier: MIT -/
import AdjacentPairBlock
import RainbowBlockTransfer

namespace AdjacentBlocksActual
open Finset EPGOrbit EPGGraph EPGGeneral EPGHole OddEPG
open FourDirectionCycle FourDirectionBlock AdjacentPairBlock RainbowBlockTransfer
abbrev V (k : ℕ) := ZMod (4*k+1)

variable {B : Type*} [Fintype B]

/-- An indexed partition of directions into balanced adjacent-pair blocks.
Only disjoint support placement is an extra geometric requirement; no
individual graph edge or rainbow-key assumptions are hidden. -/
theorem adjacent_blocks_factors (k q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) (hn : 4*k+1=3*q)
    (hc : Fintype.card (Σ _ : B,Fin 2)=k)
    (a b : B→ℕ) (d : B→Bool→Fin 2→ℕ)
    (ha : ∀ j,1≤a j) (hab : ∀ j,a j+1<b j) (hb : ∀ j,b j+1≤2*k)
    (hC : ∀ j,(univ.image (fun p : Bool×Fin 2=>d j p.1 p.2))=pairSet (a j) (b j))
    (hi : Function.Injective (fun p : Bool×(Σ _ : B,Fin 2)=>d p.2.1 p.1 p.2.2))
    (t : B→V k)
    (hsep : ∀ j l,j≠l→Disjoint
      (Set.range (translate4 (cycleVertex (signedDirections k (a j) (b j) (d j))) (t j)))
      (Set.range (translate4 (cycleVertex (signedDirections k (a l) (b l) (d l))) (t l)))) :
    HasFactors (extendedPetersen (univ.image (fun i : Σ _ : B,Fin 2=>(d i.1 false i.2:V k)))) (2*k+1) := by
  classical
  let D := fun j=>lengthCast k (d j)
  let F := fun j=>block4 (signedDirections k (a j) (b j) (d j)) (t j)
  have hloc (j : B) : Function.Injective (fun p : Bool×Fin 2=>d j p.1 p.2) := by
    intro p r he
    have he' : ((p.1,⟨j,p.2⟩) : Bool×(Σ _ : B,Fin 2))=(r.1,⟨j,r.2⟩) :=
      hi (a₁:=(p.1,⟨j,p.2⟩)) (a₂:=(r.1,⟨j,r.2⟩)) he
    exact congrArg (fun x : Bool×(Σ _ : B,Fin 2)=>(x.1,x.2.2)) he'
  have hB (j : B) :=
    adjacent_block k (a j) (b j) (ha j) (hab j) (hb j) (d j) (hC j) (hloc j) (t j)
  have hm (c : Bool) (i : Σ _ : B,Fin 2) : blockDirection D c i∈positiveLengths (4*k+1) :=
    cast_positive k (a i.1) (b i.1) (ha i.1) (hab i.1) (hb i.1) (d i.1) (hC i.1) c i.2
  have hi' : Function.Injective (fun p : Bool×(Σ _ : B,Fin 2)=>blockDirection D p.1 p.2) := by
    intro p r he
    have hp:=direction_bounds k (a p.2.1) (b p.2.1) (ha p.2.1) (hab p.2.1) (hb p.2.1)
      (d p.2.1) (hC p.2.1) p.1 p.2.2
    have hr:=direction_bounds k (a r.2.1) (b r.2.1) (ha r.2.1) (hab r.2.1) (hb r.2.1)
      (d r.2.1) (hC r.2.1) r.1 r.2.2
    have hv:=congrArg ZMod.val he
    change ((d p.2.1 p.1 p.2.2:V k)).val=((d r.2.1 r.1 r.2.2:V k)).val at hv
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
    exact hi hv
  let A := univ.image (fun p : Bool×(Σ _ : B,Fin 2)=>blockDirection D p.1 p.2)
  have hs : A⊆positiveLengths (4*k+1) := by
    intro x hx
    obtain ⟨p,_,rfl⟩:=mem_image.mp hx
    exact hm p.1 p.2
  have hcard : A.card=(positiveLengths (4*k+1)).card := by
    unfold A
    rw [card_image_of_injective _ hi',card_univ,Fintype.card_prod,Fintype.card_bool,hc,card_positiveLengths]
    omega
  have heq := eq_of_subset_of_card_le hs (by omega : (positiveLengths (4*k+1)).card≤A.card)
  have ho : ∀ x∈positiveLengths (4*k+1),∃ c i,blockDirection D c i=x := by
    intro x hx
    rw [←heq] at hx
    obtain ⟨⟨c,i⟩,_,he⟩:=mem_image.mp hx
    exact ⟨c,i,he⟩
  have hd (j l : B) (hne : j≠l) : Disjoint (Set.range (F j false)) (Set.range (F l false)) := by
    unfold F block4
    rw [range_match4,range_match4]
    exact hsep j l hne
  exact disjoint_blocks_factors k q hq hq7 hn B (fun _=>Fin 2) hc D hi' hm ho F
    (fun j=>(hB j).1) (fun j=>(hB j).2.1) hd (fun j=>(hB j).2.2)

#print axioms adjacent_blocks_factors
end AdjacentBlocksActual
