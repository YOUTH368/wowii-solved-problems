import T29Screen33

namespace Wowii384b.Marking

theorem mask29_code63 : ∀ m : Caps39, caps39Code (alwaysMask 29 m)=63 → m=(fun _=>true) := by
  intro m h
  have hMask : ∀ j : Fin 6,caps39Rank j<27 := by decide +kernel
  have hm : alwaysMask 29 m=m := by
    funext j
    exact if_pos (hMask j)
  rw [hm] at h
  have hR : ∀ (m : Caps39) (j : Fin 6), caps39Code m=63 → m j=true := by decide +kernel
  funext j
  exact hR m j h

end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem t29_dprofile33 (G : SimpleGraph V) (rr : AlwaysRanked G)
    (ht : (countSet G).card=29) (hh : (highVertices G).card=27 ∨ (highVertices G).card=28)
    (hm : caps39Code (alwaysMask 29 rr.mask)=63)
    (hRank : ∀ i : Fin (highVertices G).card, i.val<27 → i.val+2≤triangleCount G (rr.e i).val)
    (hMono : ∀ i j : Fin (highVertices G).card, i<j → j.val<27 →
      triangleCount G (rr.e i).val<triangleCount G (rr.e j).val)
    (i : Fin (highVertices G).card) : t29Degree33 i.val≤(cutNbrs G (rr.e i).val).card := by
  have hi : i.val<28 := i.isLt.trans_le (by rcases hh <;> omega)
  unfold t29Degree33
  by_cases he : i.val=27
  · rw [if_pos he]
    exact mem_highVertices.mp (rr.e i).prop
  · rw [if_neg he]
    have hi' : i.val<27 := by omega
    by_cases hi25 : i.val=25
    · rw [if_pos hi25]
      apply near_rank25_forced_degree9 G rr.e i hi25 (by rcases hh <;> omega) hi'
      · simpa only [hi25] using hRank i hi'
      · exact hMono
    · rw [if_neg hi25]
      have hr := rr.degree i
      change alwaysDegree (countSet G).card rr.mask i.val≤_ at hr
      rw [ht,alwaysDegree,if_pos hi',mask29_code63 rr.mask hm] at hr
      exact hr

theorem t29_relaxed_no_pairs_support33 (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=27) (ht : (countSet G).card=29)
    (L : Finset V) (hL : Disjoint (highVertices G) L)
    (hInd : ∀ a∈L, ∀ b∈L, a∉cutNbrs G b)
    (hLow : ∀ w∈L,2≤(cutNbrs G w).card) (hCard : 5≤L.card) :
    ∃ x a b : V, x∉highVertices G ∧ a∈highVertices G ∧ b∈highVertices G ∧
      a≠b ∧ G.Adj a x ∧ G.Adj b x := by
  classical
  have hZ := (canonical_high_two_below_count G hshape (by omega) (by omega)).1
  rcases hshape with ⟨_,hp⟩ | ⟨z,l,hz,hl,hzl,_,_,hZN⟩
  · obtain ⟨w,_,hw⟩ := mem_image.mp hZ
    have := hp w
    omega
  obtain ⟨hzH,hlH⟩ := canonical_leaf_support G hz hl hzl hZN
  have hzN : cutNbrs G z={l} := by ext v; rw [mem_cutNbrs,mem_singleton,hZN]
  have hzL : z∉L := by
    intro h
    have hD := hLow z h
    rw [hzN,card_singleton] at hD
    omega
  have hDis : Disjoint (highVertices G∪L) ({z}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwZ
    rw [mem_singleton.mp hwZ] at hw
    exact (mem_union.mp hw).elim hzH hzL
  have hAll : highVertices G∪L∪{z}=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_union_of_disjoint hDis,card_union_of_disjoint hL,card_singleton,hn,hh]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<L.card by omega)
  have hxH : x∉highVertices G := fun h=>Finset.disjoint_left.mp hL h hx
  have h2 := hLow x hx
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<(cutNbrs G x).card by omega)
  have hP (v : V) (hv : v∈cutNbrs G x) : v∈highVertices G := by
    have hAll' : v∈highVertices G∪L∪{z} := hAll.symm ▸ mem_univ v
    rcases mem_union.mp hAll' with hvL | hvZ
    · exact (mem_union.mp hvL).resolve_right (fun h=>hInd v h x hx hv)
    · have he := mem_singleton.mp hvZ
      subst v
      have ht' : x∈cutNbrs G z := mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm
      rw [hzN] at ht'
      exact (hxH ((mem_singleton.mp ht').symm ▸ hlH)).elim
  exact ⟨x,a,b,hxH,hP a ha,hP b hb,hab,(mem_cutNbrs.mp ha).symm,(mem_cutNbrs.mp hb).symm⟩

end Wowii384b.Kernel

