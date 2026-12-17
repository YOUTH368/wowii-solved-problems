
import AlwaysCap37Numeric

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_leaf_support_of_many_counts (G : SimpleGraph V) (hshape : CanonicalShape G)
    (ht : (highVertices G).card+2 ≤ (countSet G).card) :
    ∃ z w, z ∉ highVertices G ∧ w ∈ highVertices G ∧ G.Adj w z := by
  classical
  have hshape' := hshape
  rcases hshape with ⟨_,hp⟩ | ⟨z,w,hz,hw,hzw,_,_,_⟩
  · have h := countSet_le_high_add_one G hp
    omega
  · have hzP : z ∉ highVertices G := by
      intro h
      have hg := high_pos_of_canonical G hshape' h
      omega
    have hwP : w ∈ highVertices G := by
      by_contra hh
      have hL := pos_triangle_degree_ge_two G w hw
      have hH : ¬ 3 ≤ (cutNbrs G w).card := fun h => hh (mem_highVertices.mpr h)
      have hD : (cutNbrs G w).card=2 := by omega
      obtain ⟨T,hT,hwT⟩ := (triangleCount_pos_iff G w).mp hw
      have hsub : T.erase w ⊆ cutNbrs G w := by
        intro a ha
        obtain ⟨hna,haT⟩ := mem_erase.mp ha
        exact mem_cutNbrs.mpr (hT.isClique hwT haT hna.symm)
      have he : T.erase w = cutNbrs G w := by
        apply eq_of_subset_of_card_le hsub
        rw [hD,card_erase_of_mem hwT,hT.card_eq]
      have hzT : z ∈ T := erase_subset _ _ (he.symm ▸ mem_cutNbrs.mpr hzw.symm)
      have := (triangleCount_pos_iff G z).mpr ⟨T,hT,hzT⟩
      omega
    exact ⟨z,w,hzP,hwP,hzw.symm⟩

theorem AlwaysRanked.sponsorSet37 {G : SimpleGraph V} (r : AlwaysRanked G)
    (hshape : CanonicalShape G) :
    ∃ S : Finset V, S ⊆ r.pool ∧
      S.card = always37Sponsors (countSet G).card (highVertices G).card r.mask ∧
      ∀ w ∈ S, ∃ z ∈ cutNbrs G w, z ∉ r.pool := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases he : alwaysLeaf37 t h r.mask
  · obtain ⟨ht,hh,hI⟩ := he
    have hge : (highVertices G).card+2 ≤ (countSet G).card := by
      change h+2≤t; omega
    obtain ⟨z,w,hz,hw,hezw⟩ := canonical_leaf_support_of_many_counts G hshape hge
    have hC : r.centers = ∅ := card_eq_zero.mp (r.cardCenters.trans hI)
    have hwP : w ∈ r.pool := mem_sdiff.mpr ⟨hw,by simp [hC]⟩
    refine ⟨{w},singleton_subset_iff.mpr hwP,?_,?_⟩
    · change ({w} : Finset V).card = always37Sponsors t h r.mask
      rw [always37Sponsors,if_pos ⟨ht,hh,hI⟩,card_singleton]
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      exact ⟨z,mem_cutNbrs.mpr hezw,fun h => hz (mem_sdiff.mp h).1⟩
  · obtain ⟨S,hSP,hS,hN⟩ := r.largestCapSponsors
    refine ⟨S,hSP,?_,hN⟩
    change S.card = always37Sponsors t h r.mask
    rw [always37Sponsors,if_neg he]
    exact hS

/-- Apply the numeric score to actual sampled marks of a canonical graph. -/
theorem always_ranked_omission37 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 37)
    (ht19 : 19 ≤ (countSet G).card) (ht38 : (countSet G).card < 38)
    (hMod : (countSet G).card%2=1)
    (hh : (highVertices G).card=(countSet G).card-2 ∨ (highVertices G).card=(countSet G).card-1)
    (r : AlwaysRanked G)
    (hExc : ¬ alwaysResidual37 (countSet G).card (highVertices G).card r.mask) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  let P := r.pool
  let C := r.centers
  let p := alwaysP t h r.mask
  let k := alwaysK37 p
  let g := always37Gain t p k
  let N := cutNbrs G
  have hp : P.card = p := r.cardPool
  have hBig : 11 ≤ p := always37Pool_large t h r.mask ht19 (by omega)
  have hb : p-1 ≤ 2*k := alwaysK37_half p
  obtain ⟨S,hSP,hSc,hS⟩ := r.sponsorSet37 hshape
  obtain ⟨L1,L2,h12,hHL,hInd,hLow,hL1,hL2,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1∪L2
  have hPH : P ⊆ highVertices G := sdiff_subset
  have hPC : Disjoint P C := Finset.disjoint_left.mpr (fun _ hv h => (mem_sdiff.mp hv).2 h)
  have hPL : Disjoint P L := Finset.disjoint_left.mpr (fun _ hv h => (Finset.disjoint_left.mp hHL) (hPH hv) h)
  have hCL : Disjoint C L := Finset.disjoint_left.mpr (fun _ hv h => (Finset.disjoint_left.mp hHL) (r.centerHigh hv) h)
  have hLowC (v : V) (hv : v ∈ L) : Disjoint (N v) C ∧ 2 ≤ (N v).card :=
    ⟨r.lowNoCenters v (fun h => (Finset.disjoint_left.mp hHL) h hv),hLow v hv⟩
  have h1 (v : V) (hv : v ∈ L1) : (P ∩ N v).card ≤ 2 :=
    (card_le_card (fun _ h => mem_inter.mpr ⟨hPH (mem_inter.mp h).1,(mem_inter.mp h).2⟩)).trans (hL1 v hv)
  have h2 (v : V) (hv : v ∈ L2) : (P ∩ N v).card ≤ 1 :=
    (card_le_card (fun _ h => mem_inter.mpr ⟨hPH (mem_inter.mp h).1,(mem_inter.mp h).2⟩)).trans (hL2 v hv)
  have hLowSum : (36-h)*(p-2).choose k ≤ L1.card*(p-2).choose k+L2.card*(p-1).choose k := by
    have hCov : 36-h ≤ L1.card+2*L2.card := by
      change Fintype.card V-h-1 ≤ L1.card+2*L2.card at hCover
      omega
    calc
      _ ≤ (L1.card+2*L2.card)*(p-2).choose k := Nat.mul_le_mul_right _ hCov
      _ = L1.card*(p-2).choose k + L2.card*(2*(p-2).choose k) := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (pair_bonus_dominates p k (by omega) hb)) _
  have hD (v : V) (hv : v ∈ P) : r.nominal v ≤ (N v).card := by
    rw [r.nominal_eq v (hPH hv)]
    simpa only [Equiv.apply_symm_apply] using r.degree (r.e.symm ⟨v,hPH hv⟩)
  have hDcap (v : V) (hv : v ∈ P) : 3 ≤ r.nominal v ∧ r.nominal v ≤ 10 := by
    rw [r.nominal_eq v (hPH hv)]
    exact alwaysDegree_bounds t _ r.mask (by omega)
  have hScore0 : p.choose k*((t+1)/2-1) <
      alwaysHighAt t h r.mask k + (36-h)*(p-2).choose k + S.card*g := by
    have hh' : S.card = always37Sponsors t h r.mask := hSc
    rw [hh']
    exact always37Score t h r.mask ht19 ht38 hMod hh hExc
  have hScore1 : p.choose k*((t+1)/2-1) <
      alwaysHighAt t h r.mask k + (L1.card*(p-2).choose k+L2.card*(p-1).choose k) + S.card*g :=
    hScore0.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hLowSum _) _)
  have hSum : (∑ v ∈ P, nominalNumerator p (r.nominal v) k) +
      (∑ v ∈ C, alwaysCenterNumerator p (N v).card k) = alwaysHighAt t h r.mask k := r.sumHighAt k
  have hScore : P.card.choose k*((t+1)/2-1) <
      (∑ v ∈ P, nominalNumerator P.card (r.nominal v) k) +
      (∑ v ∈ C, alwaysCenterNumerator P.card (N v).card k) +
        (L1.card*(P.card-2).choose k+L2.card*(P.card-1).choose k) + S.card*g := by
    rw [hp,hSum]
    exact hScore1
  have hCap' (v : V) (hv : v ∈ P) : r.nominal v ≤ P.card-1 := by
    rw [hp]; have := (hDcap v hv).2; omega
  have hGain (v : V) (hv : v ∈ P) : g ≤
      oneFixedNumerator P.card (r.nominal v) k-nominalNumerator P.card (r.nominal v) k := by
    rw [hp]
    rw [r.nominal_eq v (hPH hv)]
    exact always37Gain_le t p k _ r.mask (by omega)
  obtain ⟨K,_,hK⟩ := always_exists_of_score P C L1 L2 S N r.nominal k ((t+1)/2-1) g
    hPC hPL hCL h12 hSP (fun _ _ h => G.irrefl (mem_cutNbrs.1 h)) hD
    (fun v hv => (by have := (hDcap v hv).1; omega)) hCap' hGain hS r.centerNeighbors r.link
    hLowC h1 h2 hScore
  change (t+1)/2-1 < (alwaysOmit N L C K).card at hK
  refine ⟨alwaysOmit N L C K,?_,by omega⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haO,hbO⟩ := withCapOmissions_sound N L C (K∪C)
    (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hInd v hv
  exact ⟨a,b,haO,hbO,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩

theorem canonical_omission_order37_small (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 37)
    (ht17 : (countSet G).card ≤ 17) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases hh : t ≤ h
  · exact omission_of_high_enough G hh
  obtain ⟨L1,L2,hd,_,hInd,hLow,_,_,hCover⟩ :=
    exists_low_cover_of_canonical G hc (by omega) hshape
  let L := L1∪L2
  have hLc : L.card = L1.card+L2.card := card_union_of_disjoint hd
  have hL : (t+1)/2 ≤ L.card := by
    change Fintype.card V-h-1 ≤ L1.card+2*L2.card at hCover
    change t ≤ 17 at ht17
    omega
  have he : augmentOmit (cutNbrs G) L ∅ = L := by
    ext x
    simp only [augmentOmit,omitMarked,filter_empty,empty_union,omitLow,mem_filter,
      disjoint_empty_right,true_and]
    exact ⟨fun h => h.1,fun hx => ⟨hx,hLow x hx⟩⟩
  refine ⟨L,?_,hL⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hab,haL,hbL⟩ := augmentOmit_sound (cutNbrs G) L ∅
    (fun _ _ h => mem_cutNbrs.2 (mem_cutNbrs.1 h).symm) hInd v (he.symm ▸ hv)
  rw [he] at haL hbL
  exact ⟨a,b,haL,hbL,hab,mem_cutNbrs.1 ha,mem_cutNbrs.1 hb⟩


#print axioms canonical_leaf_support_of_many_counts
#print axioms always_ranked_omission37
#print axioms canonical_omission_order37_small
end Wowii384b.Kernel
