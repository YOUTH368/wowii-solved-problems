/- SPDX-License-Identifier: MIT -/
import CompositeOddTwistFullTransport
import CompositeCyclicList
import CompositePairCycles

namespace CompositeOddTwistActual
open Finset EPGOrbit EPGGeneral CompositeOddPairPrimitives
open CompositeOddTwistTransport CompositeOddTwistFullTransport CompositeFullRowExpansion
open CompositeCyclicList CompositeTwistBase CompositeTwistBaseCover

theorem placed_list_cycle (k R m d t : ℕ) [NeZero m]
    (hn : k+1=(R+1)*m) (hd : m.Coprime d) (ht : t < m) (hmod : d*t≡1 [MOD m])
    (b : Bool) (W : List (X m)) (a : X m)
    (hN : W.Nodup) (hS : ∀ x,x∈W ↔ good m R x) (hhead : W.head?=some a)
    (hChain : (W++[a]).IsChain (fullClass b m R (t:ZMod m))) :
    ∃ C : CompositeOddPairPrimitives.V k → CompositeOddPairPrimitives.V k, Function.Bijective C  ∧ 
      ∀ z,colorEdge k R m d t b s(C z,C (z+1)) := by
  let f := place k R m d
  let L := W.map f
  have hL : L.Nodup := hN.map_on (fun x hx y hy he => place_injOn k R m d hn hd
    ((hS x).mp hx) ((hS y).mp hy) he)
  have hSp : ∀ z : CompositeOddPairPrimitives.V k,z∈L := by
    intro z
    obtain ⟨x,hx,he⟩ := place_surjGood k R m d hn hd z
    exact List.mem_map.mpr ⟨x,(hS x).mpr hx,he⟩
  have hlen : L.length=k+1 := by rw [list_length_card L hL hSp,ZMod.card]
  have hne : L ≠ [] := List.length_pos_iff.mp (by omega)
  have hheadL : L.head hne=f a := by
    have he : L.head?=some (f a) := by simp [L,hhead]
    rw [List.head?_eq_some_head hne] at he
    exact Option.some.inj he
  have ha : a∈W := List.mem_of_head? hhead
  have hGood (x : X m) (hx : x∈W++[a]) : good m R x := by
    rcases List.mem_append.mp hx with hx|hx
    · exact (hS x).mp hx
    · have he : x=a := List.mem_singleton.mp hx
      subst x
      exact (hS a).mp ha
  have hMapped : (L++[L.head hne]).IsChain (fun x y=>colorEdge k R m d t b s(x,y)) := by
    rw [hheadL,show L++[f a]=(W++[a]).map f by simp [L],List.isChain_map]
    apply hChain.imp_of_mem_imp
    intro x y hx hy hxy
    exact full_class_color k R m d t hn ht hmod b x y (hGood x hx) (hGood y hy) hxy
  exact cyclic_list_enumeration (k+1) L hlen hL hSp hne _ hMapped

/-- Complete Hamilton pair obtained by transporting the two expanded
coordinate cycles. This is an actual graph-level partition. -/
theorem pair_from_full_lists (k R m d t : ℕ) [NeZero m] (hk : 2 ≤ k)
    (hn : k+1=(R+1)*m) (hd : m.Coprime d) (ht : t < m) (hmod : d*t≡1 [MOD m])
    (hpos : ({(((R+1)*d:ℕ):CompositeOddPairPrimitives.V k),1}:Finset (CompositeOddPairPrimitives.V k))⊆positiveLengths (k+1))
    (hne : (((R+1)*d:ℕ):CompositeOddPairPrimitives.V k) ≠ 1)
    (hLists : ∀ b : Bool, ∃ W : List (X m), ∃ a : X m,
      W.Nodup  ∧  (∀ x,x∈W ↔ good m R x)  ∧  W.head?=some a  ∧ 
      (W++[a]).IsChain (fullClass b m R (t:ZMod m))) :
    PairDecomp k (((R+1)*d:ℕ):CompositeOddPairPrimitives.V k) 1 := by
  obtain ⟨W,a,hN,hS,hhead,hChain⟩ := hLists false
  obtain ⟨L,b,hN',hS',hhead',hChain'⟩ := hLists true
  obtain ⟨C,hC,hE⟩ := placed_list_cycle k R m d t hn hd ht hmod false W a hN hS hhead hChain
  obtain ⟨D,hD,hF⟩ := placed_list_cycle k R m d t hn hd ht hmod true L b hN' hS' hhead' hChain'
  have hdis : Disjoint (cyclicOrderCover C) (cyclicOrderCover D) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hf
    exact color_edge_disjoint k R m d t hn (NeZero.pos m) hd hpos hne e (hz ▸ hE z) (hw ▸ hF w)
  have hsub : cyclicOrderCover C ∪ cyclicOrderCover D ⊆ edgeCover ({(((R+1)*d:ℕ):CompositeOddPairPrimitives.V k),1}:Finset (CompositeOddPairPrimitives.V k)) := by
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
      exact color_edge_mem k R m d t false _ (hE z)
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
      exact color_edge_mem k R m d t true _ (hF z)
  have hno : NoOpposite ({(((R+1)*d:ℕ):CompositeOddPairPrimitives.V k),1}:Finset (CompositeOddPairPrimitives.V k)) := by
    intro x hx hn'
    exact positiveLengths_noOpposite x (hpos hx) (hpos hn')
  refine ⟨C,D,hC,hD,hdis,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [card_edgeCover _ hno,Finset.card_union_of_disjoint hdis,cyclic_cover_card hk C hC,
    cyclic_cover_card hk D hD,Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton,ZMod.card]
  omega

#print axioms placed_list_cycle
#print axioms pair_from_full_lists
end CompositeOddTwistActual
