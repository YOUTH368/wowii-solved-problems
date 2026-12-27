/- SPDX-License-Identifier: MIT -/
import CompositeGridLiftTransport

namespace CompositeGridLiftPair
open Finset CompositeColoredGrid CompositeGridSeamInput CompositeGenericSeamSplice
open CompositeGridLiftTransport CompositeCyclicList

theorem seamOrigins_tag_iff {A m : ℕ} (hA : 0 < A) {c : Fin m}
    (C : GridCycle A m c) (j : Fin m) :
    j.val∈seamOrigins C ↔ ∃ i,C.tags i=(true,⟨A-1,by omega⟩,j) := by
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    have hs := (mem_filter.mp hi).2
    refine ⟨i,Prod.ext hs.1 (Prod.ext ?_ (Fin.ext he))⟩
    apply Fin.ext
    have hr := hs.2
    change (C.tags i).2.1.val+1=A at hr
    change (C.tags i).2.1.val=A-1
    omega
  · rintro ⟨i,hi⟩
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [hi]
      exact ⟨rfl,by change A-1+1=A;omega⟩
    · rw [hi]

theorem seamOrigins_disjoint {A m : ℕ} (hA : 0 < A) {c : Fin m} (P : ColoredPair A m c)
    (j : Fin m) : ¬(j.val∈seamOrigins P.first ∧ j.val∈seamOrigins P.second) := by
  rintro ⟨h1,h2⟩
  obtain ⟨i,hi⟩ := (seamOrigins_tag_iff hA P.first j).mp h1
  obtain ⟨l,hl⟩ := (seamOrigins_tag_iff hA P.second j).mp h2
  exact P.disjoint i l (hi.trans hl.symm)

theorem seamOrigins_cover {A m : ℕ} (hA : 0 < A) {c : Fin m} (P : ColoredPair A m c)
    (j : Fin m) : j.val∈seamOrigins P.first ∨ j.val∈seamOrigins P.second := by
  rcases P.cover (true,⟨A-1,by omega⟩,j) with h|h
  · exact Or.inl ((seamOrigins_tag_iff hA P.first j).mpr h)
  · exact Or.inr ((seamOrigins_tag_iff hA P.second j).mpr h)

theorem tagColor_disjoint {A m : ℕ} (hA : 0 < A) {c : Fin m} (P : ColoredPair A m c)
    (R : ℕ) (e : Tag (A+R) m) :
    ¬(tagColor P.first R e ∧ tagColor P.second R e) := by
  rintro ⟨h1,h2⟩
  unfold tagColor at h1 h2
  by_cases hr : e.2.1.val < A
  · rw [dif_pos hr] at h1 h2
    obtain ⟨i,hi⟩ := h1
    obtain ⟨j,hj⟩ := h2
    exact P.disjoint i j (hi.trans hj.symm)
  · rw [dif_neg hr] at h1 h2
    cases hb : e.1
    · simp only [hb,Bool.false_eq_true,if_false] at h1 h2
      rcases seamOrigins_cover hA P (nextIndex e.2.2) with h|h
      · exact h1 h
      · exact h2 h
    · simp only [hb,if_true] at h1 h2
      by_cases hf : e.2.1.val+1=A+R
      · rw [if_pos hf] at h1 h2
        exact seamOrigins_disjoint hA P e.2.2 ⟨h1,h2⟩
      · rw [if_neg hf] at h1 h2
        by_cases hp : (e.2.1.val-A)%2=0
        · rw [if_pos hp] at h1 h2
          exact seamOrigins_disjoint hA P (nextIndex e.2.2) ⟨h1,h2⟩
        · rw [if_neg hp] at h1 h2
          exact seamOrigins_disjoint hA P e.2.2 ⟨h1,h2⟩

theorem nextIndex_noTwo (N : ℕ) (hN : 3 ≤ N) (i : Fin N) :
    nextIndex (nextIndex i) ≠ i := by
  intro he
  have h := congrArg Fin.val he
  change (((i.val+1)%N)+1)%N=i.val at h
  rw [Nat.mod_add_mod] at h
  have hmode : i.val+2 ≡ i.val [MOD N] := by
    change (i.val+2)%N=i.val%N
    rw [Nat.mod_eq_of_lt i.isLt]
    simpa [add_assoc] using h
  have h2 : 2 ≡ 0 [MOD N] := Nat.ModEq.add_left_cancel' i.val (by simpa using hmode)
  change 2%N=0%N at h2
  rw [Nat.mod_eq_of_lt (by omega : 2 < N),Nat.zero_mod] at h2
  omega

theorem cycle_tags_injective {A m : ℕ} {c : Fin m} (hN : 3 ≤ A*m)
    (C : Fin (A*m)→Vertex A m) (hC : Function.Injective C)
    (tags : Fin (A*m)→Tag A m)
    (hI : ∀ i,edgeRep c (tags i)=s(C i,C (nextIndex i))) : Function.Injective tags := by
  intro i j he
  have h := (hI i).symm.trans ((congrArg (edgeRep c) he).trans (hI j))
  rw [Sym2.eq_iff] at h
  rcases h with h|h
  · exact hC h.1
  · have hi := hC h.1
    have hj := hC h.2
    exact False.elim (nextIndex_noTwo _ hN j (by rw [←hi,hj]))

/-- Build the actual lifted tagged cycle from the exact closed-list
splice. Each traversed edge carries its assigned color tag. -/
theorem lift_cycle {A m : ℕ} (hA : 0 < A) {c : Fin m} (C : GridCycle A m c)
    (hN : 3 ≤ A*m) (hC : HasHSeam C) (R : ℕ) (hR : R%2=0) (hR0 : 0 < R) :
    ∃ Q : GridCycle (A+R) m c, ∀ i,tagColor C R (Q.tags i) := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt c.isLt
  obtain ⟨W,a,hW,hGood,hHead,hChain⟩ := colored_cycle_spliced hA C hN hC R hR hR0
  let place : V (Vertex A m)→Vertex (A+R) m := liftPlace R hR0 hm
  let L := W.map place
  have hL : L.Nodup := by
    apply List.Nodup.map_on _ hW
    intro x hx y hy he
    exact liftPlace_injOn R hR0 hm ((hGood x).mp hx) ((hGood y).mp hy) he
  have hS : ∀ z,z∈L := by
    intro z
    obtain ⟨x,hx,rfl⟩ := liftPlace_surjGood R hR0 hm z
    exact List.mem_map.mpr ⟨x,(hGood x).mpr hx,rfl⟩
  have hlen : L.length=(A+R)*m := by rw [list_length_card L hL hS]; simp
  have hn : 3 ≤ (A+R)*m := by nlinarith
  have : NeZero ((A+R)*m) := ⟨by omega⟩
  have hne : L≠[] := List.length_pos_iff.mp (by omega)
  have hhead : L.head?=some (place a) := by simp [L,List.head?_map,hHead]
  have ha : L.head hne=place a := by rw [List.head?_eq_some_head hne] at hhead; exact Option.some.inj hhead
  let Rel := fun x y : Vertex (A+R) m=> ∃ e : Tag (A+R) m,tagColor C R e ∧ edgeRep c e=s(x,y)
  have hchain' : (L++[L.head hne]).IsChain Rel := by
    have hsub : ∀ x∈W++[a],Good m R x := by
      intro x hx
      rw [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx|he
      · exact (hGood x).mp hx
      · subst x
        exact (hGood a).mp (List.mem_of_head? hHead)
    change (W.map place++[L.head hne]).IsChain Rel
    rw [ha,←List.map_singleton,←List.map_append,List.isChain_map]
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have he := List.isChain_iff_getElem.mp hChain i hi
    exact liftClass_hasTag hA C R hR0 hm _ _ (hsub _ (List.getElem_mem _)) (hsub _ (List.getElem_mem _)) he
  obtain ⟨D,hD,hAdj⟩ := cyclic_list_enumeration ((A+R)*m) L hlen hL hS hne Rel hchain'
  let vertices := fun i : Fin ((A+R)*m)=>D (i.val:ZMod ((A+R)*m))
  have hV : Function.Bijective vertices := by
    constructor
    · intro i j he
      have h := congrArg ZMod.val (hD.injective he)
      exact Fin.ext (by simpa [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using h)
    · intro z
      obtain ⟨x,rfl⟩ := hD.surjective z
      exact ⟨zindex _ x,by simp [vertices,zindex]⟩
  have hA' (i : Fin ((A+R)*m)) : Rel (vertices i) (vertices (nextIndex i)) := by
    have h := hAdj (i.val:ZMod ((A+R)*m))
    change Rel (D (i.val:ZMod ((A+R)*m))) (D (((i.val+1)%((A+R)*m):ℕ):ZMod ((A+R)*m)))
    rw [ZMod.natCast_mod, Nat.cast_add,Nat.cast_one]
    exact h
  let tags := fun i=>Classical.choose (hA' i)
  have ht (i) := Classical.choose_spec (hA' i)
  exact ⟨⟨vertices,tags,hV,cycle_tags_injective hn vertices hV.injective tags (fun i=>(ht i).2),fun i=>(ht i).2⟩,
    fun i=>(ht i).1⟩

theorem pair_tags_cover {A m : ℕ} {c : Fin m}
    (D E : GridCycle A m c) (hd : ∀ i j,D.tags i ≠ E.tags j) :
    ∀ e,(∃ i,D.tags i=e) ∨ (∃ i,E.tags i=e) := by
  classical
  let S := (univ : Finset (Fin (A*m))).image D.tags
  let T := (univ : Finset (Fin (A*m))).image E.tags
  have hS : S.card=A*m := by simp [S,card_image_of_injective _ D.tags_injective]
  have hT : T.card=A*m := by simp [T,card_image_of_injective _ E.tags_injective]
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    obtain ⟨j,_,hj⟩ := mem_image.mp hf
    exact hd i j (hi.trans hj.symm)
  have hcard : (S∪T).card=(univ : Finset (Tag A m)).card := by
    rw [card_union_of_disjoint hdis,hS,hT,card_univ,Fintype.card_prod,Fintype.card_prod]
    simp
    omega
  have hEq : S∪T=(univ : Finset (Tag A m)) := eq_of_subset_of_card_le (subset_univ _) (by omega)
  intro e
  have he : e∈S∪T := by rw [hEq]; simp
  rw [mem_union] at he
  rcases he with he|he
  · obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact Or.inl ⟨i,hi⟩
  · obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact Or.inr ⟨i,hi⟩

/-- Two complementary colored cycles lift together. Both horizontal
seam presences persist; vertical seam presence also persists separately. -/
theorem lift_colored_pair {A m : ℕ} (hA : 0 < A) (_hm : 3 ≤ m) {c : Fin m}
    (P : ColoredPair A m c) (hN : 3 ≤ A*m)
    (hP : HasHSeam P.first∧HasHSeam P.second) (R : ℕ) (hR : R%2=0) (hR0 : 0 < R) :
    ∃ Q : ColoredPair (A+R) m c,
      (HasHSeam Q.first∧HasHSeam Q.second) ∧
      (HasVSeam P.first→HasVSeam Q.first) ∧ (HasVSeam P.second→HasVSeam Q.second) := by
  classical
  obtain ⟨D,hD⟩ := lift_cycle hA P.first hN hP.1 R hR hR0
  obtain ⟨E,hE⟩ := lift_cycle hA P.second hN hP.2 R hR hR0
  have hd (i j) : D.tags i ≠ E.tags j := by
    intro he
    exact tagColor_disjoint hA P R _ ⟨hD i,he.symm ▸ hE j⟩
  have hc := pair_tags_cover D E hd
  let Q : ColoredPair (A+R) m c := ⟨D,E,hd,hc⟩
  have hfind (e : Tag (A+R) m) (he : tagColor P.first R e) : ∃ i,D.tags i=e := by
    rcases hc e with h|⟨j,hj⟩
    · exact h
    · exact False.elim (tagColor_disjoint hA P R e ⟨he,hj ▸ hE j⟩)
  have hfind' (e : Tag (A+R) m) (he : tagColor P.second R e) : ∃ i,E.tags i=e := by
    rcases hc e with ⟨j,hj⟩|h
    · exact False.elim (tagColor_disjoint hA P R e ⟨hj ▸ hD j,he⟩)
    · exact h
  refine ⟨Q,⟨?_,?_⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := hP.1
    let j := (P.first.tags i).2.2
    let e : Tag (A+R) m := (true,⟨A+R-1,by omega⟩,j)
    have hj : j.val∈seamOrigins P.first := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have he : tagColor P.first R e := by
      unfold tagColor e
      simp [show ¬ A+R-1 < A by omega,show A+R-1+1=A+R by omega,hj]
    obtain ⟨l,hl⟩ := hfind e he
    exact ⟨l,by change (D.tags l).1=true ∧ (D.tags l).2.1.val+1=A+R; rw [hl]; exact ⟨rfl,by change A+R-1+1=A+R;omega⟩⟩
  · obtain ⟨i,hi⟩ := hP.2
    let j := (P.second.tags i).2.2
    let e : Tag (A+R) m := (true,⟨A+R-1,by omega⟩,j)
    have hj : j.val∈seamOrigins P.second := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have he : tagColor P.second R e := by
      unfold tagColor e
      simp [show ¬ A+R-1 < A by omega,show A+R-1+1=A+R by omega,hj]
    obtain ⟨l,hl⟩ := hfind' e he
    exact ⟨l,by change (E.tags l).1=true ∧ (E.tags l).2.1.val+1=A+R; rw [hl]; exact ⟨rfl,by change A+R-1+1=A+R;omega⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hfind _ (embed_tag_color P.first R i)
    refine ⟨j,?_⟩
    change (D.tags j).1=false ∧ (D.tags j).2.2.val+1=m
    rw [hj]
    exact hi
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hfind' _ (embed_tag_color P.second R i)
    refine ⟨j,?_⟩
    change (E.tags j).1=false ∧ (E.tags j).2.2.val+1=m
    rw [hj]
    exact hi

#print axioms seamOrigins_tag_iff
#print axioms seamOrigins_disjoint
#print axioms seamOrigins_cover
#print axioms tagColor_disjoint
#print axioms nextIndex_noTwo
#print axioms cycle_tags_injective
#print axioms lift_cycle
#print axioms pair_tags_cover
#print axioms lift_colored_pair
end CompositeGridLiftPair
