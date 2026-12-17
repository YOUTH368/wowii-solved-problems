
import AlwaysCapRank
import AlwaysCapMarkSum

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def AlwaysRanked.centers {G : SimpleGraph V} (r : AlwaysRanked G) : Finset V :=
  (alwaysIndices (countSet G).card r.mask).image r.center

noncomputable def AlwaysRanked.pool {G : SimpleGraph V} (r : AlwaysRanked G) : Finset V :=
  highVertices G \ r.centers

theorem AlwaysRanked.centerHigh {G : SimpleGraph V} (r : AlwaysRanked G) :
    r.centers ⊆ highVertices G := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨i,_,he⟩ := r.centerIndex j hj
  rw [he]
  exact (r.e i).prop

theorem AlwaysRanked.centerInjective {G : SimpleGraph V} (r : AlwaysRanked G) :
    Set.InjOn r.center (alwaysIndices (countSet G).card r.mask : Set (Fin 6)) := by
  intro j hj l hl h
  obtain ⟨i,hi,hei⟩ := r.centerIndex j hj
  obtain ⟨k,hk,hek⟩ := r.centerIndex l hl
  rw [hei,hek] at h
  have he : i=k := r.e.injective (Subtype.ext h)
  exact caps39Rank_inj (hi.symm.trans ((congrArg (fun v => v.val) he).trans hk))

theorem AlwaysRanked.cardCenters {G : SimpleGraph V} (r : AlwaysRanked G) :
    r.centers.card = (alwaysIndices (countSet G).card r.mask).card :=
  card_image_of_injOn r.centerInjective

theorem AlwaysRanked.cardPool {G : SimpleGraph V} (r : AlwaysRanked G) :
    r.pool.card = alwaysP (countSet G).card (highVertices G).card r.mask := by
  rw [AlwaysRanked.pool,card_sdiff_of_subset r.centerHigh,r.cardCenters]
  rfl

theorem AlwaysRanked.centerAtRank {G : SimpleGraph V} (r : AlwaysRanked G)
    (i : Fin (highVertices G).card) :
    (r.e i).val ∈ r.centers ↔ i.val ∈ alwaysSlots (countSet G).card r.mask := by
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := mem_image.mp h
    obtain ⟨k,hk,hjk⟩ := r.centerIndex j hj
    have he : k=i := r.e.injective (Subtype.ext (hjk.symm.trans hji))
    exact mem_image.mpr ⟨j,hj,hk.symm.trans (congrArg (fun i => i.val) he)⟩
  · intro hi
    obtain ⟨j,hj,hji⟩ := mem_image.mp hi
    obtain ⟨k,hk,hjk⟩ := r.centerIndex j hj
    have he : k=i := Fin.ext (hk.trans hji)
    exact mem_image.mpr ⟨j,hj,hjk.trans (congrArg (fun i => (r.e i).val) he)⟩

theorem AlwaysRanked.centerNeighbors {G : SimpleGraph V} (r : AlwaysRanked G) :
    ∀ c ∈ r.centers, cutNbrs G c ⊆ r.pool := by
  intro c hc v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  refine mem_sdiff.mpr ⟨(r.cap j hj).2.2 hv,?_⟩
  intro h
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  exact r.independent j hj l hl (mem_cutNbrs.mp hv)

theorem AlwaysRanked.link {G : SimpleGraph V} (r : AlwaysRanked G) :
    ∀ w c, c ∈ r.centers → c ∈ cutNbrs G w → cutNbrs G c ⊆ insert w (cutNbrs G w) := by
  intro w c hc hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  exact cutNbrs_sub_insert_of_simplicial G (r.center j) w (r.cap j hj).2.1
    (mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm)

theorem AlwaysRanked.lowNoCenters {G : SimpleGraph V} (r : AlwaysRanked G) :
    ∀ v ∉ highVertices G, Disjoint (cutNbrs G v) r.centers := by
  intro v hv
  exact Finset.disjoint_left.mpr (fun c he hc =>
    hv (mem_sdiff.mp (r.centerNeighbors c hc (mem_cutNbrs.mpr (mem_cutNbrs.mp he).symm))).1)

noncomputable def AlwaysRanked.nominal {G : SimpleGraph V} (r : AlwaysRanked G) (v : V) : ℕ := by
  classical
  exact if hv : v ∈ highVertices G then alwaysDegree (countSet G).card r.mask (r.e.symm ⟨v,hv⟩).val
    else 0

theorem AlwaysRanked.nominal_eq {G : SimpleGraph V} (r : AlwaysRanked G) (v : V)
    (hv : v ∈ highVertices G) :
    r.nominal v = alwaysDegree (countSet G).card r.mask (r.e.symm ⟨v,hv⟩).val :=
  dif_pos hv

theorem AlwaysRanked.sumHigh {G : SimpleGraph V} (r : AlwaysRanked G) :
    let t := (countSet G).card
    let h := (highVertices G).card
    let p := alwaysP t h r.mask
    let k := alwaysK p
    (∑ v ∈ r.pool, nominalNumerator p (r.nominal v) k) +
      (∑ v ∈ r.centers, alwaysCenterNumerator p (cutNbrs G v).card k) =
        alwaysHigh t h r.mask := by
  classical
  dsimp only
  unfold alwaysHigh
  dsimp only
  let t := (countSet G).card
  let h := (highVertices G).card
  let p := alwaysP t h r.mask
  let k := alwaysK p
  have hC : (∑ v ∈ r.centers, alwaysCenterNumerator p (cutNbrs G v).card k) =
      ∑ j ∈ alwaysIndices t r.mask, alwaysCenterNumerator p (j.val+3) k := by
    rw [AlwaysRanked.centers,Finset.sum_image (fun _ hj _ hl h => r.centerInjective hj hl h)]
    apply sum_congr rfl
    intro j hj
    rw [(r.cap j hj).1]
  have hP : (∑ v ∈ r.pool, nominalNumerator p (r.nominal v) k) =
      ∑ i : Fin h, if i.val ∈ alwaysSlots t r.mask then 0
        else nominalNumerator p (alwaysDegree t r.mask i.val) k := by
    let H := highVertices G
    let F v := if v ∈ r.centers then 0 else nominalNumerator p (r.nominal v) k
    have hF v : (if v ∉ r.centers then nominalNumerator p (r.nominal v) k else 0) = F v := by
      by_cases h : v∈r.centers <;> simp [F,h]
    have hp : r.pool = H.filter (fun v => v ∉ r.centers) := by
      ext v; simp [AlwaysRanked.pool,H]
    rw [hp,sum_filter]
    simp only [hF]
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv r.e.symm
    intro v
    have hEq : (r.e (r.e.symm v)).val = v.val := congrArg Subtype.val (r.e.apply_symm_apply v)
    have hiff := (r.centerAtRank (r.e.symm v)).symm
    rw [hEq] at hiff
    change (r.e.symm v).val ∈ alwaysSlots t r.mask ↔ v.val ∈ r.centers at hiff
    simp only [F,hiff,r.nominal_eq v.val v.prop]
    rfl
  rw [hP,hC]

/-- For the one no-cap maximal-diversity profile, the actual zero leaf
supplies the fixed unmarked neighbor. Other profiles use a largest cap. -/
theorem AlwaysRanked.sponsorSet {G : SimpleGraph V} (r : AlwaysRanked G)
    (hn : Fintype.card V = 39) (hshape : CanonicalShape G) :
    ∃ S : Finset V, S ⊆ r.pool ∧
      S.card = alwaysSponsorCount (countSet G).card (highVertices G).card r.mask ∧
      ∀ v ∈ S, ∃ a ∈ cutNbrs G v, a ∉ r.pool := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  let I := alwaysIndices t r.mask
  by_cases hx : t=39 ∧ h=37 ∧ I.card=0
  · have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
      rw [card_univ,hn]
      exact hx.1
    have hinj : Function.Injective (triangleCount G) := fun _ _ h =>
      Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
    obtain ⟨z,x,l,a,b,_,_,hzP,_,hlP,_,_,_,hZ,_⟩ :=
      canonical_two_low_structure G hshape (by change Fintype.card V=h+2; omega) hinj
    have hEmpty : r.centers = ∅ := card_eq_zero.mp (r.cardCenters.trans hx.2.2)
    have hl : l ∈ r.pool := mem_sdiff.mpr ⟨hlP,by simp [hEmpty]⟩
    have hz : z ∉ r.pool := fun h => hzP (mem_sdiff.mp h).1
    have hzl : l ∈ cutNbrs G z := hZ.symm ▸ mem_singleton_self l
    refine ⟨{l},singleton_subset_iff.mpr hl,?_,?_⟩
    · change ({l} : Finset V).card = alwaysSponsorCount t h r.mask
      unfold alwaysSponsorCount
      rw [if_pos hx,card_singleton]
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      exact ⟨z,mem_cutNbrs.mpr (mem_cutNbrs.mp hzl).symm,hz⟩
  · have hd : alwaysSponsorCount t h r.mask = caps39High (alwaysMask t r.mask) := if_neg hx
    rcases caps39_largest_center (alwaysMask t r.mask) with h0 | ⟨j,hj,hEq⟩
    · refine ⟨∅,empty_subset _,?_,by simp⟩
      change (∅ : Finset V).card = alwaysSponsorCount t h r.mask
      rw [hd,h0,card_empty]
    · have hc : r.center j ∈ r.centers := mem_image.mpr ⟨j,hj,rfl⟩
      refine ⟨cutNbrs G (r.center j),r.centerNeighbors _ hc,?_,?_⟩
      · exact (r.cap j hj).1.trans (hd.trans hEq).symm
      · intro v hv
        exact ⟨r.center j,mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm,fun h => (mem_sdiff.mp h).2 hc⟩

#print axioms AlwaysRanked.sumHigh
#print axioms AlwaysRanked.sponsorSet
end Wowii384b.Kernel
