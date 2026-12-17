import MaxCutBalanced33
import LowNeighborsBudget34

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem incidentPair_clique (G : SimpleGraph V) (v : V) {A : Finset V}
    (hA : A∈incidentPairImage G v) : G.IsClique (A:Set V) := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
  intro a ha b hb hn
  exact (mem_triangleFamily.mp hT).1.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) hn

theorem triangleCount_of_bounded_sameSide (G : SimpleGraph V) (c : V → Bool)
    (m : ℕ) (hSides : ∀ b, (highSide G c b).card=m)
    (hMatch : ∀ v∈highVertices G, ((cutNbrs G v).filter (fun x=>c x=c v)).card≤1)
    (v : V) (hv : v∈highVertices G) :
    triangleCount G v≤m+m/2+(Fintype.card V-(highVertices G).card) := by
  classical
  let H := highVertices G
  let N := cutNbrs G
  let K := highSide G c (!c v)
  let I := incidentPairImage G v
  let Q := I.filter (fun A=>A⊆H)
  let R := I.filter (fun A=>¬ A⊆H)
  let U := Q.filter (fun A=>A⊆K)
  let W := Q.filter (fun A=>¬ A⊆K)
  have hK : K.card=m := hSides _
  have hP {A : Finset V} (h : A∈I) : A⊆N v ∧ A.card=2 :=
    mem_powersetCard.mp (incidentPairImage_sub G v h)
  have hM {x y z : V} (hx : x∈H) (hyn : y∈N x) (hzn : z∈N x)
      (hyc : c y=c x) (hzc : c z=c x) : y=z :=
    (Finset.card_le_one.mp (hMatch x hx)) y (mem_filter.mpr ⟨hyn,hyc⟩)
      z (mem_filter.mpr ⟨hzn,hzc⟩)
  have hUM {A : Finset V} (hA : A∈U) : A∈I ∧ A⊆K := by
    exact ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp hA).2⟩
  have hUdis : (↑U:Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    change Disjoint A B
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    have hAc := (hP (hUM hA).1).2
    have hBc := (hP (hUM hB).1).2
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (A.erase x).card=1 by rw [card_erase_of_mem hx,hAc])
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (B.erase x).card=1 by rw [card_erase_of_mem hxB,hBc])
    have hyA := mem_of_mem_erase (hy.symm ▸ mem_singleton_self y)
    have hzB := mem_of_mem_erase (hz.symm ▸ mem_singleton_self z)
    have hyne := (mem_erase.mp (hy.symm ▸ mem_singleton_self y)).1
    have hzne := (mem_erase.mp (hz.symm ▸ mem_singleton_self z)).1
    have hX := highSide_mem.mp ((hUM hA).2 hx)
    have hY := highSide_mem.mp ((hUM hA).2 hyA)
    have hZ := highSide_mem.mp ((hUM hB).2 hzB)
    have hEq : y=z := hM hX.1
      (mem_cutNbrs.mpr (incidentPair_clique G v (hUM hA).1 hx hyA hyne.symm))
      (mem_cutNbrs.mpr (incidentPair_clique G v (hUM hB).1 hxB hzB hzne.symm))
      (hY.2.trans hX.2.symm) (hZ.2.trans hX.2.symm)
    apply hne
    rw [←insert_erase hx,←insert_erase hxB,hy,hz,hEq]
  have hUsub : U.biUnion id⊆K := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    exact (hUM hA).2 hx
  have hU2 : 2*U.card≤m := by
    have h := card_le_card hUsub
    rw [card_biUnion hUdis,hK] at h
    have hC : ∑ A∈U,A.card = U.card*2 := by
      rw [sum_const_nat (fun A hA=>(hP (hUM hA).1).2)]
    change (∑ A∈U,A.card)≤m at h
    rw [hC] at h
    omega
  have hWmem {A : Finset V} (hA : A∈W) : A∈I ∧ A⊆H ∧ ¬A⊆K :=
    ⟨(mem_filter.mp (mem_filter.mp hA).1).1,(mem_filter.mp (mem_filter.mp hA).1).2,(mem_filter.mp hA).2⟩
  have hSame {A : Finset V} (hA : A∈W) : ∃ x∈A,c x=c v := by
    by_contra he
    apply (hWmem hA).2.2
    intro x hx
    refine highSide_mem.mpr ⟨(hWmem hA).2.1 hx,?_⟩
    have hne : c x≠c v := fun h=>he ⟨x,hx,h⟩
    exact Bool.eq_not_of_ne hne
  have hWbd : W.card≤m := by
    by_cases hW : W.Nonempty
    · obtain ⟨A,hA⟩ := hW
      obtain ⟨a,ha,hac⟩ := hSame hA
      have hAn := (hP (hWmem hA).1).1 ha
      have ha' {B : Finset V} (hB : B∈W) : a∈B := by
        obtain ⟨b,hb,hbc⟩ := hSame hB
        have he := hM hv hAn ((hP (hWmem hB).1).1 hb) hac hbc
        exact he.symm ▸ hb
      have hE : W.card≤(K.powersetCard 1).card := by
        apply card_le_card_of_injOn (fun A=>A.erase a)
        · intro B hB
          apply mem_powersetCard.mpr
          refine ⟨?_,by rw [card_erase_of_mem (ha' hB),(hP (hWmem hB).1).2]⟩
          intro b hb
          obtain ⟨hbne,hbB⟩ := mem_erase.mp hb
          refine highSide_mem.mpr ⟨(hWmem hB).2.1 hbB,?_⟩
          have he : c b≠c v := fun h=>hbne (hM hv ((hP (hWmem hB).1).1 hbB) hAn h hac)
          exact Bool.eq_not_of_ne he
        · intro C hC D hD he
          change C.erase a=D.erase a at he
          rw [←insert_erase (ha' hC),←insert_erase (ha' hD),he]
      rwa [card_powersetCard,Nat.choose_one_right,hK] at hE
    · simp [Finset.not_nonempty_iff_eq_empty.mp hW]
  let L := Hᶜ∩N v
  have hRs : R⊆L.biUnion (fun z=>I.filter (fun A=>z∈A)) := by
    intro A hA
    obtain ⟨hI,hNot⟩ := mem_filter.mp hA
    obtain ⟨z,hzA,hzH⟩ : ∃ z∈A,z∉H := by
      by_contra he
      exact hNot (fun z hz=>by by_contra hc; exact he ⟨z,hz,hc⟩)
    exact mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨mem_compl.mpr hzH,(hP hI).1 hzA⟩,mem_filter.mpr ⟨hI,hzA⟩⟩
  have hRbd : R.card≤Fintype.card V-H.card := by
    refine (card_le_card hRs).trans (card_biUnion_le.trans ?_)
    have hsum : (∑ _z∈L,(1:ℕ))=L.card := by simp
    have hM' : ∑ z∈L,(I.filter (fun A=>z∈A)).card≤∑ _z∈L,(1:ℕ) := by
      apply sum_le_sum
      intro z hz
      have hLz : z∉H := mem_compl.mp (mem_inter.mp hz).1
      have hd : ¬ 3≤(cutNbrs G z).card := fun he=>hLz (mem_highVertices.mpr he)
      exact (incidentPairs_through_neighbor_card G v z (mem_inter.mp hz).2).trans (by omega)
    have hLbd : L.card≤Fintype.card V-H.card := by
      rw [←card_compl]
      exact card_le_card inter_subset_left
    rw [hsum] at hM'
    exact hM'.trans hLbd
  have hSum := card_filter_add_card_filter_not (s:=I) (p:=fun A=>A⊆H)
  have hSum2 := card_filter_add_card_filter_not (s:=Q) (p:=fun A=>A⊆K)
  change Q.card+R.card=I.card at hSum
  change U.card+W.card=Q.card at hSum2
  rw [incidentPairImage_card G v] at hSum
  change R.card≤Fintype.card V-(highVertices G).card at hRbd
  omega

theorem no_failure_even_high_cross_three (G : SimpleGraph V) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1)
    (hSize : m/2+Fintype.card V-(2*m)+1<m)
    (hDeg : ∀ (c : V → Bool), (∀ f, cutScore G f≤cutScore G c) → Fails G →
      ∀ v∈highVertices G,3≤(crossNbrs G c v).card) : ¬ Fails G := by
  classical
  intro hF
  obtain ⟨c,_,hC⟩ := Finset.exists_max_image (univ : Finset (V → Bool)) (cutScore G)
    ⟨fun _=>false,mem_univ _⟩
  have hMax (f : V → Bool) : cutScore G f≤cutScore G c := hC f (mem_univ _)
  have hSides := highSide_balanced_of_failure G c hMax m hH hT hF
  have hM (v : V) (hv : v∈highVertices G) :
      ((cutNbrs G v).filter (fun x=>c x=c v)).card≤1 :=
    highSameNbr_card_le_one G c hMax m hH hT hF _ (fun w hw=>hDeg c hMax hF w (highSide_mem.mp hw).1)
      v (highSide_mem.mpr ⟨hv,rfl⟩)
  let D := m+m/2+(Fintype.card V-2*m)
  have hN : 2*m≤Fintype.card V := by rw [←hH]; exact card_le_univ _
  have hBound (v : V) : triangleCount G v≤D := by
    by_cases hv : v∈highVertices G
    · simpa only [D,hH] using triangleCount_of_bounded_sameSide G c m hSides hM v hv
    · have hle : (cutNbrs G v).card≤2 := by
        have : ¬ 3≤(cutNbrs G v).card := fun h=>hv (mem_highVertices.mpr h)
        omega
      have h := (triangleCount_le_choose_cutNbrs G v).trans (Nat.choose_le_choose 2 hle)
      have h' : 1≤D := by unfold D; omega
      exact h.trans h'
  have hsub : countSet G⊆Finset.range (D+1) := by
    intro q hq
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    exact mem_range.mpr (Nat.lt_succ_of_le (hBound v))
  have hCard := card_le_card hsub
  rw [card_range,hT] at hCard
  unfold D at hCard
  omega

theorem no_failure_even_high_min_four (G : SimpleGraph V) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1)
    (hSize : m/2+Fintype.card V-(2*m)+1<m)
    (hDeg : ∀ v∈highVertices G,4≤(cutNbrs G v).card) : ¬ Fails G := by
  apply no_failure_even_high_cross_three G m hH hT hSize
  intro c hMax hF v hv
  have hStrict := maximal_cut_strict_high G c hMax m hH hT hF v hv
  have := hDeg v hv
  omega

#print axioms no_failure_even_high_min_four
end Wowii384b.Kernel

