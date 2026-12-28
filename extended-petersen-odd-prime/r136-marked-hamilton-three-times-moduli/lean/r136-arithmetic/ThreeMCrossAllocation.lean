/- SPDX-License-Identifier: MIT -/
import ThreeMSelected
import ThreeMCross
import ThreeMAllocation
namespace ThreeMCrossAllocation
open Finset ThreeMBlocks ThreeMInventory ThreeMSelected ThreeMCross ThreeMAllocation

theorem cross_rep {m : ℕ} {X : Finset ℕ} {d u : ℕ} (hm : 0<m)
    (hd : d∈fullOdd m X) (hu : (n m).Coprime u) :
    ThreeMBlocks.fold (n m) (u*(3*d))∈cf m X d := by
  have hj := (mem_filter.mp (mem_filter.mp hd).1).1
  obtain ⟨hdm,_,hdne,_⟩:=mem_J.mp hj
  have hlt : d<m := lt_of_le_of_ne (Nat.le_of_dvd hm hdm) hdne
  have hn : 0<n m := by unfold n;omega
  have hdn : 3*d∣n m := mul_dvd_mul_left _ hdm
  have hx : ThreeMBlocks.fold (n m) (u*(3*d))∈Cclass m d :=
    unit_fold_class hn hu hdn (by unfold n;omega)
  exact mem_inter.mpr ⟨(mem_filter.mp hd).2 hx,hx⟩

theorem cf_subC' {m : ℕ} {X : Finset ℕ} {d : ℕ} (hd : d∈J m) :
    cf m X d⊆C' m X := by
  intro x hx
  exact mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_biUnion.mpr ⟨d,hd,(mem_inter.mp hx).2⟩⟩

theorem unit_not_C' {m : ℕ} {X : Finset ℕ} {u : ℕ} (hu : (n m).Coprime u) :
    u∉C' m X := by
  intro h
  obtain ⟨d,hd,hx⟩:=mem_biUnion.mp (mem_inter.mp h).2
  have hg := (mem_filter.mp hx).2
  have he := hu.gcd_eq_one
  omega

/-- Allocate cross-centres first. Exactly one selected direction is removed
from each of the chosen completely selected odd classes, with no other removal. -/
theorem allocateCross {m : ℕ} (X D U : Finset ℕ)
    (hm : 0<m) (ho : Odd m) (h3 : ¬3∣m) (hF : 4*m<5*m.totient)
    (hD : D⊆fullOdd m X) (hU : ∀ u∈U,(n m).Coprime u)
    (hc : D.card=2*U.card) :
    ∃ R⊆C' m X, (∀ d∈J m,(R∩cf m X d).card=if d∈D then 1 else 0) ∧
      Partition (n m) (R∪U) := by
  suffices aux : ∀ t : ℕ, ∀ D U : Finset ℕ, U.card=t →
      D⊆fullOdd m X → (∀u∈U,(n m).Coprime u) → D.card=2*U.card →
      ∃ R⊆C' m X, (∀ d∈J m,(R∩cf m X d).card=if d∈D then 1 else 0) ∧
        Partition (n m) (R∪U) by
    exact aux _ D U rfl hD hU hc
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro D U ht hD hU hc
    by_cases hu0 : U.Nonempty
    · obtain ⟨u,hu⟩:=hu0
      have hup : 0<U.card := card_pos.mpr ⟨u,hu⟩
      obtain ⟨d,hd,e,he,hde⟩:=one_lt_card.mp (show 1<D.card by omega)
      let D' := (D.erase d).erase e
      let U' := U.erase u
      have hD' : D'⊆D := (erase_subset e (D.erase d)).trans (erase_subset d D)
      have hU' : U'⊆U := erase_subset u U
      have he' : e∈D.erase d := mem_erase.mpr ⟨hde.symm,he⟩
      have hDc : D'.card=D.card-2 := by dsimp [D'];rw [card_erase_of_mem he',card_erase_of_mem hd];omega
      have hUc : U'.card=U.card-1 := card_erase_of_mem hu
      obtain ⟨R,hR,hRcard,hRpart⟩ := ih U'.card (by omega) D' U' rfl
        (hD'.trans hD) (fun v hv=>hU v (hU' hv)) (by omega)
      let x := ThreeMBlocks.fold (n m) (u*(3*d))
      let y := ThreeMBlocks.fold (n m) (u*(3*e))
      have hx : x∈cf m X d := cross_rep hm (hD hd) (hU u hu)
      have hy : y∈cf m X e := cross_rep hm (hD he) (hU u hu)
      have hdJ : d∈J m := (mem_filter.mp (mem_filter.mp (hD hd)).1).1
      have heJ : e∈J m := (mem_filter.mp (mem_filter.mp (hD he)).1).1
      have hxC := cf_subC' hdJ hx
      have hyC := cf_subC' heJ hy
      have hxy : x≠y := fun h => disjoint_left.mp (cf_disjoint hde) hx (h.symm ▸ hy)
      have hux : u≠x := fun h => unit_not_C' (hU u hu) (h.symm ▸ hxC)
      have huy : u≠y := fun h => unit_not_C' (hU u hu) (h.symm ▸ hyC)
      have hdD' : d∉D' := by simp [D']
      have heD' : e∉D' := by simp [D']
      have hxd : x∉R := by
        intro h
        have hh := hRcard d hdJ
        simp only [if_neg hdD',card_eq_zero] at hh
        have : x∈R∩cf m X d := mem_inter.mpr ⟨h,hx⟩
        rw [hh] at this
        exact notMem_empty _ this
      have hyd : y∉R := by
        intro h
        have hh:=hRcard e heJ
        simp only [if_neg heD',card_eq_zero] at hh
        have : y∈R∩cf m X e := mem_inter.mpr ⟨h,hy⟩
        rw [hh] at this
        exact notMem_empty _ this
      have huR : u∉R := fun h => unit_not_C' (hU u hu) (hR h)
      have hxU : x∉U := fun h => unit_not_C' (hU x h) hxC
      have hyU : y∉U := fun h => unit_not_C' (hU y h) hyC
      obtain ⟨hd3,he3,hod,hoe,hdne,hdd,hee,hw,hmk⟩:=cross_sizes ho hm h3 hF hdJ heJ hde
      have hgood : GoodBlock (n m) {u,x,y} := by
        right;right;right
        exact ⟨u,x,y,3*d,3*e,hux,huy,hxy,rfl,hU u hu,hd3,he3,hod,hoe,hdne,hdd,hee,rfl,rfl,hw,hmk⟩
      let R' := insert x (insert y R)
      have hR' : R'⊆C' m X := by
        intro z hz
        simp only [R',mem_insert] at hz
        rcases hz with rfl|rfl|h
        · exact hxC
        · exact hyC
        · exact hR h
      have hsep : Disjoint (R∪U') ({u,x,y}:Finset ℕ) := by
        rw [disjoint_left]
        intro z hz h
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl
        · exact (mem_union.mp hz).elim huR (by simp [U'])
        · exact (mem_union.mp hz).elim hxd (fun h=>hxU (hU' h))
        · exact (mem_union.mp hz).elim hyd (fun h=>hyU (hU' h))
      have hcover : R∪U'∪{u,x,y}=R'∪U := by
        ext z
        simp only [R',U',mem_union,mem_insert,mem_singleton,mem_erase]
        by_cases h:z=u
        · subst z; simp [hu]
        · simp [h];tauto
      refine ⟨R',hR',?_, hcover ▸ partition_union hRpart (partition_singleBlock hgood) hsep⟩
      intro i hi
      have hxiff : x∈cf m X i ↔ i=d := by
        constructor
        · intro h
          by_contra hh
          exact disjoint_left.mp (cf_disjoint (fun h => hh h.symm)) hx h
        · intro h
          subst i
          exact hx
      have hyiff : y∈cf m X i ↔ i=e := by
        constructor
        · intro h
          by_contra hh
          exact disjoint_left.mp (cf_disjoint (fun h => hh h.symm)) hy h
        · intro h
          subst i
          exact hy
      have hcard := hRcard i hi
      by_cases hid:i=d
      · subst i
        have heq : R'∩cf m X d={x} := by
          have hh : R∩cf m X d=∅ := (by simpa [hdD'] using hcard)
          ext z
          simp only [R',mem_inter,mem_insert,mem_singleton]
          have hn : y∉cf m X d := fun h=>hde (hyiff.mp h)
          constructor
          · rintro ⟨rfl|rfl|h,h'⟩
            · rfl
            · exact (hn h').elim
            · have : z∈R∩cf m X d := mem_inter.mpr ⟨h,h'⟩
              rw [hh] at this
              exact (notMem_empty _ this).elim
          · intro h
            subst z
            exact ⟨Or.inl rfl,hx⟩
        rw [heq,card_singleton,if_pos hd]
      · by_cases hie:i=e
        · subst i
          have heq : R'∩cf m X e={y} := by
            have hh : R∩cf m X e=∅ := (by simpa [heD'] using hcard)
            ext z
            simp only [R',mem_inter,mem_insert,mem_singleton]
            have hn : x∉cf m X e := fun h=>hde (hxiff.mp h).symm
            constructor
            · rintro ⟨rfl|rfl|h,h'⟩
              · exact (hn h').elim
              · rfl
              · have : z∈R∩cf m X e := mem_inter.mpr ⟨h,h'⟩
                rw [hh] at this
                exact (notMem_empty _ this).elim
            · intro h
              subst z
              exact ⟨Or.inr (Or.inl rfl),hy⟩
          rw [heq,card_singleton,if_pos he]
        · have heq : R'∩cf m X i=R∩cf m X i := by
            ext z
            simp only [R',mem_inter,mem_insert]
            constructor
            · rintro ⟨rfl|rfl|h,h'⟩
              · exact (hid (hxiff.mp h')).elim
              · exact (hie (hyiff.mp h')).elim
              · exact ⟨h,h'⟩
            · rintro ⟨h,h'⟩
              exact ⟨Or.inr (Or.inr h),h'⟩
          rw [heq,hcard]
          have hi' : i∈D' ↔ i∈D := by simp [D',hid,hie]
          simp only [hi']
    · have hU0 : U=∅ := not_nonempty_iff_eq_empty.mp hu0
      have hD0 : D=∅ := by simpa [hU0] using hc
      refine ⟨∅,empty_subset _,?_,?_⟩
      · intro i hi
        simp [hD0]
      · simp only [hU0,union_empty]
        exact partition_empty _

#print axioms cross_rep
#print axioms cf_subC'
#print axioms unit_not_C'
#print axioms allocateCross
end ThreeMCrossAllocation
