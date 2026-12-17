import Order35Final

namespace Wowii384b.Marking
open Finset

def alwaysK35 (p : ℕ) : ℕ :=
  if p=28 ∨ p=29 then 17 else if p=30 then 18 else alwaysK p

theorem alwaysK35_half (p : ℕ) : p-1≤2*alwaysK35 p := by
  unfold alwaysK35
  split
  · rename_i h
    rcases h with h | h <;> omega
  · split
    · omega
    · exact alwaysK_half p

def alwaysResidual35 (t h : ℕ) (m : Caps39) : Prop :=
  let c := caps39Code (alwaysMask t m)
  (t=33 ∧ 62≤c) ∨ (t=35 ∧ ((h=33 ∧ 59≤c) ∨ (h=34 ∧ 60≤c)))

instance (t h : ℕ) (m : Caps39) : Decidable (alwaysResidual35 t h m) :=
  inferInstanceAs (Decidable ((t=33 ∧ 62≤caps39Code (alwaysMask t m)) ∨
    (t=35 ∧ ((h=33 ∧ 59≤caps39Code (alwaysMask t m)) ∨
      (h=34 ∧ 60≤caps39Code (alwaysMask t m))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 19000 in
theorem always35FastScore :
    ∀ (t : Fin 36) (extra : Bool) (m : Caps39), 19≤t.val → t.val%2=1 →
      let h := baselineH t.val extra
      let p := alwaysP t.val h m
      let k := alwaysK35 p
      ¬ alwaysResidual35 t.val h m →
      fastChoose p k*((t.val+1)/2-1) <
        fastAlwaysHighAt t.val h m k + (34-h)*fastChoose (p-2) k +
          caps39High (alwaysMask t.val m) * capMinGain p k := by decide +kernel

theorem always35Score (t h : ℕ) (m : Caps39)
    (ht19 : 19≤t) (ht36 : t<36) (hOdd : t%2=1) (hh : h=t-2 ∨ h=t-1)
    (hExc : ¬ alwaysResidual35 t h m) :
    let p := alwaysP t h m
    let k := alwaysK35 p
    p.choose k*((t+1)/2-1) <
      alwaysHighAt t h m k + (34-h)*(p-2).choose k +
        caps39High (alwaysMask t m)*capMinGain p k := by
  have haux (b : Bool) (he : baselineH t b=h) :
      let p := alwaysP t h m
      let k := alwaysK35 p
      p.choose k*((t+1)/2-1) <
        alwaysHighAt t h m k + (34-h)*(p-2).choose k +
          caps39High (alwaysMask t m)*capMinGain p k := by
    have q := always35FastScore ⟨t,ht36⟩ b m ht19 hOdd
    dsimp only at q
    rw [he] at q
    simpa only [fastChoose_eq,fastAlwaysHighAt_eq] using q hExc
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

#print axioms always35FastScore
end Wowii384b.Marking

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem always_ranked_omission35 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 35)
    (ht19 : 19 ≤ (countSet G).card) (ht36 : (countSet G).card < 36)
    (hMod : (countSet G).card%2=1)
    (hh : (highVertices G).card=(countSet G).card-2 ∨ (highVertices G).card=(countSet G).card-1)
    (r : AlwaysRanked G)
    (hExc : ¬ alwaysResidual35 (countSet G).card (highVertices G).card r.mask) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  let P := r.pool
  let C := r.centers
  let p := alwaysP t h r.mask
  let k := alwaysK35 p
  let g := capMinGain p k
  let N := cutNbrs G
  have hp : P.card = p := r.cardPool
  have hBig : 11 ≤ p := always37Pool_large t h r.mask ht19 (by omega)
  have hb : p-1 ≤ 2*k := alwaysK35_half p
  obtain ⟨S,hSP,hSc,hS⟩ := r.largestCapSponsors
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
  have hLowSum : (34-h)*(p-2).choose k ≤ L1.card*(p-2).choose k+L2.card*(p-1).choose k := by
    have hCov : 34-h ≤ L1.card+2*L2.card := by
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
  have hDcap (v : V) (hv : v ∈ P) : 3 ≤ r.nominal v ∧ r.nominal v ≤ 9 := by
    rw [r.nominal_eq v (hPH hv)]
    exact ⟨(alwaysDegree_bounds t _ r.mask (by omega)).1,always36_degree_le t _ r.mask ht36⟩
  have hScore0 : p.choose k*((t+1)/2-1) <
      alwaysHighAt t h r.mask k + (34-h)*(p-2).choose k + S.card*g := by
    have hh' : S.card = caps39High (alwaysMask t r.mask) := hSc
    rw [hh']
    exact always35Score t h r.mask ht19 ht36 hMod hh hExc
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
    exact capMinGain_le p k _ (alwaysDegree_bounds t _ r.mask (by omega)).1
      (always36_degree_le t _ r.mask ht36)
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
theorem canonical_omission_order35_small (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 35)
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


#print axioms always_ranked_omission35
#print axioms canonical_omission_order35_small
end Wowii384b.Kernel