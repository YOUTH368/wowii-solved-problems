
import AlwaysCapGraphSetup

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Apply the numeric score to actual sampled marks of a canonical graph. -/
theorem always_ranked_omission39 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 39)
    (ht21 : 21 ≤ (countSet G).card) (ht40 : (countSet G).card < 40)
    (hMod : (countSet G).card%2=1)
    (hh : (highVertices G).card=(countSet G).card-2 ∨ (highVertices G).card=(countSet G).card-1)
    (r : AlwaysRanked G) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  let P := r.pool
  let C := r.centers
  let p := alwaysP t h r.mask
  let k := alwaysK p
  let g := alwaysGain p k
  let N := cutNbrs G
  have hp : P.card = p := r.cardPool
  have hBig : 13 ≤ p := alwaysPool_large t h r.mask ht21 (by omega)
  have hb : p-1 ≤ 2*k := alwaysK_half p
  obtain ⟨S,hSP,hSc,hS⟩ := r.sponsorSet hn hshape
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
  have hLowSum : (38-h)*(p-2).choose k ≤ L1.card*(p-2).choose k+L2.card*(p-1).choose k := by
    have hCov : 38-h ≤ L1.card+2*L2.card := by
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
    exact alwaysDegree_bounds t _ r.mask ht40
  have hScore0 : p.choose k*((t+1)/2-1) <
      alwaysHigh t h r.mask + (38-h)*(p-2).choose k + S.card*g := by
    have hh' : S.card = alwaysSponsorCount t h r.mask := hSc
    rw [hh']
    exact always39Score t h r.mask ht21 ht40 hMod hh
  have hScore1 : p.choose k*((t+1)/2-1) <
      alwaysHigh t h r.mask + (L1.card*(p-2).choose k+L2.card*(p-1).choose k) + S.card*g :=
    hScore0.trans_le (Nat.add_le_add_right (Nat.add_le_add_left hLowSum _) _)
  have hSum : (∑ v ∈ P, nominalNumerator p (r.nominal v) k) +
      (∑ v ∈ C, alwaysCenterNumerator p (N v).card k) = alwaysHigh t h r.mask := r.sumHigh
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
    exact alwaysGain_le p k (r.nominal v) (hDcap v hv).1 (hDcap v hv).2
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

theorem canonical_omission_order39_small (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 39)
    (ht19 : (countSet G).card ≤ 19) :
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
    change t ≤ 19 at ht19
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

theorem canonical_omission_order39 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 39) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases hBig : t ≤ h
  · exact omission_of_high_enough G hBig
  by_cases hSmall : t ≤ 19
  · exact canonical_omission_order39_small G hc hshape hn hSmall
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t ≤ 39 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r⟩ := exists_always_ranked G (by omega) (by omega) (by omega)
  exact always_ranked_omission39 G hc hshape hn (by omega) (by omega) hOdd' hh r

#print axioms always_ranked_omission39
#print axioms canonical_omission_order39
end Wowii384b.Kernel
