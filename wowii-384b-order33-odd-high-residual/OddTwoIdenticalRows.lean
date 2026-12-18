import OddTripleCanonicalExclusion
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Capacity and triangle-threshold aggregation for the two identical crossing rows. -/
theorem oddTwoIdentical_aggregate (G : SimpleGraph V) (A B T K H J : Finset V)
    (hJ : J⊆K) (hKC : K.card=2)
    (hLightT : ∀ v∈T, triangleCount G v≤26)
    (hLightR : ∀ v∈B\K, triangleCount G v≤26)
    (hLightJ : ∀ v∈J, triangleCount G v≤26)
    (hCap : ∀ w∈J, (cutNbrs G w ∩ (A\T)).card≤1)
    (hBranch : ∀ v∈H, ∃ w∈J, G.Adj w v)
    (hHeavy : ∀ v∈(A\T)\H, 26<triangleCount G v →
      (∀ w∈K, G.Adj w v))
    (hEmpty : J=∅ → ∀ v∈A\T, triangleCount G v≤27)
    (hInj : Set.InjOn (triangleCount G) ((A∪B : Finset V) : Set V))
    (hNeed : 4≤((A∪B).filter (fun v => 26<triangleCount G v)).card) : False := by
  classical
  let D := (A\T).filter (fun v => 26<triangleCount G v)
  let Q := K\J
  have hSub : (A∪B).filter (fun v => 26<triangleCount G v) ⊆ D∪Q := by
    intro v hv
    obtain ⟨hv,hτ⟩ := mem_filter.mp hv
    rcases mem_union.mp hv with hvA|hvB
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA,
        fun he => (Nat.not_lt_of_ge (hLightT v he)) hτ⟩,hτ⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨
        by_contra (fun he => (Nat.not_lt_of_ge (hLightR v (mem_sdiff.mpr ⟨hvB,he⟩))) hτ),
        fun he => (Nat.not_lt_of_ge (hLightJ v he)) hτ⟩))
  have hUp := (card_le_card hSub).trans (card_union_le (s:=D) (t:=Q))
  have hQC : Q.card=2-J.card := by
    dsimp [Q]
    rw [card_sdiff_of_subset hJ,hKC]
  have hJC := (card_le_card hJ).trans_eq hKC
  by_cases hE : J=∅
  · have hD : D.card≤1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨hu,huτ⟩ := mem_filter.mp hu
      obtain ⟨hv,hvτ⟩ := mem_filter.mp hv
      have hu' := hEmpty hE u hu
      have hv' := hEmpty hE v hv
      exact hInj (mem_coe.mpr (mem_union.mpr (Or.inl (mem_sdiff.mp hu).1)))
        (mem_coe.mpr (mem_union.mpr (Or.inl (mem_sdiff.mp hv).1))) (by omega)
    omega
  · have hD : D.card ≤ J.card := by
      have hCov (v : V) (hv : v∈D) : ∃ w∈J, G.Adj w v := by
        obtain ⟨hv,hτ⟩ := mem_filter.mp hv
        by_cases hH : v∈H
        · exact hBranch v hH
        · obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr hE
          exact ⟨w,hw,hHeavy v (mem_sdiff.mpr ⟨hv,hH⟩) hτ w (hJ hw)⟩
      calc
        _ ≤ ∑ w∈J,(cutNbrs G w ∩ D).card := odd_cover_card_le_incidence G J D hCov
        _ ≤ ∑ _w∈J, 1 := sum_le_sum (fun w hw => (card_le_card
          (Finset.inter_subset_inter (fun _ h => h) (show D ⊆ A\T from filter_subset _ _))).trans (hCap w hw))
        _ = _ := by simp
    omega
#print axioms oddTwoIdentical_aggregate

/-- Adding two mutually nonadjacent vertices with two witnesses each forces an actual shared row-three blocker. -/
theorem oddTwoIdentical_add_pair (G : SimpleGraph V) (B : Finset V)
    (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    {a b : V} (haB : a∉B) (hbB : b∉B) (hab : a≠b)
    (hRow : ∀ v∈B, 3≤((cutNbrs G v)\B).card)
    (hFresh : ∀ v∈({a,b}:Finset V), 2≤((cutNbrs G v)\(B∪{a,b})).card) :
    ∃ w∈B, ((cutNbrs G w)\B).card=3 ∧ G.Adj w a ∧ G.Adj w b := by
  classical
  let P : Finset V := {a,b}
  have hPB : Disjoint B P := Finset.disjoint_left.mpr (by
    intro v hvB hv
    simp only [P,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact haB hvB
    · exact hbB hvB)
  have hC : (B∪P).card=((countSet G).card+1)/2 := by
    rw [card_union_of_disjoint hPB]
    simpa [P,hab] using hSize
  by_contra hn
  apply hF
  refine ⟨B∪P,?_,by omega⟩
  intro v hv
  have hw : 2≤((cutNbrs G v)\(B∪P)).card := by
    rcases mem_union.mp hv with hvB|hvP
    · let N := cutNbrs G v\B
      have hR := hRow v hvB
      have hEq : (cutNbrs G v)\(B∪P)=N\P := by ext x; simp [N]; tauto
      rw [hEq]
      have hS := card_sdiff_add_card_inter N P
      have hI : (N∩P).card≤2 := (card_le_card inter_subset_right).trans (by simp [P,hab])
      by_contra hbad
      have hI2 : (N∩P).card=2 := by change 3≤N.card at hR; omega
      have hR3 : N.card=3 := by change 3≤N.card at hR; omega
      have he : N∩P=P := eq_of_subset_of_card_le inter_subset_right (by rw [hI2]; simp [P,hab])
      have hAdj (w : V) (hw : w∈P) : G.Adj v w := by
        have hu : w∈N∩P := he.symm ▸ hw
        exact mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hu).1).1
      exact hn ⟨v,hvB,hR3,hAdj a (by simp [P]),hAdj b (by simp [P])⟩
    · exact hFresh v hvP
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1<((cutNbrs G v)\(B∪P)).card)
  exact ⟨x,y,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2,hxy,
    mem_cutNbrs.mp (mem_sdiff.mp hx).1,mem_cutNbrs.mp (mem_sdiff.mp hy).1⟩

#print axioms oddTwoIdentical_add_pair

omit [Fintype V] in
private theorem oddTwo_inter_le {X Y X' Y' : Finset V}
    (hX : X⊆X') (hY : Y⊆Y') : X∩Y ⊆ X'∩Y' :=
  Finset.inter_subset_inter hX hY

private theorem oddTwo_mixed_cap (G : SimpleGraph V) (X Y : Finset V) :
    ∑ x∈X,(cutNbrs G x ∩ Y).card ≤ X.card*Y.card := by
  calc
    _ ≤ ∑ _x∈X, Y.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
    _ = _ := by rw [sum_const_nat (m:=Y.card) (fun _ _ => rfl)]

private theorem oddTwo_noedge_cap (G : SimpleGraph V) (K : Finset V)
    (hN : ∀ u∈K, ∀ v∈K, ¬G.Adj u v)
    (Y : Finset V) (hDeg : ∀ u ∈ Y\K, (cutNbrs G u∩Y).card≤1) :
    (oddEdgePairs G Y).card≤(Y\K).card := by
  let E (w : V) := ((cutNbrs G w)∩Y).image (fun v => ({w,v}:Finset V))
  have hS : oddEdgePairs G Y ⊆ (Y\K).biUnion E := by
    intro s hs
    obtain ⟨u,v,hu,hv,had,rfl⟩ := (odd_mem_edgePairs G Y s).mp hs
    by_cases hUK : u∈K
    · have hVK : v∉K := fun h => hN u hUK v h had
      exact mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,hVK⟩,
        mem_image.mpr ⟨u,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hu⟩,pair_comm _ _⟩⟩
    · exact mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨hu,hUK⟩,
        mem_image.mpr ⟨v,mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩,rfl⟩⟩
  calc
    _ ≤ ((Y\K).biUnion E).card := card_le_card hS
    _ ≤ ∑ u∈Y\K,(E u).card := card_biUnion_le
    _ ≤ ∑ _u∈Y\K,1 := sum_le_sum fun u hu => card_image_le.trans (hDeg u hu)
    _ = _ := by simp

/-- Triangle counts on the smaller side and on nonbranching larger-side vertices. -/
theorem oddTwoIdentical_triangle_caps (G : SimpleGraph V) (A B T K : Finset V)
    (hAB : Disjoint A B) (hK : K⊆B) (hKC : K.card=2)
    (hBC : B.card=14) (hUC : (A\T).card=13)
    (hRowT : ∀ t∈T, cutNbrs G t∩B=K)
    (hDegR : ∀ v∈B\K, (cutNbrs G v∩B).card≤1)
    (hLow : ∀ v∈A∪B, ∑ l∈(cutNbrs G v\(A∪B)), ((cutNbrs G l).card-1)≤1)
    (hH : ((A\T).filter (fun u => 2≤(cutNbrs G u∩A).card)).card≤2) :
    (∀ v∈B\K, triangleCount G v≤26) ∧
      (∀ u∈A\T, (cutNbrs G u∩A).card≤1 → 26<triangleCount G u →
        (∀ k∈K, G.Adj k u) ∧ 0<(cutNbrs G u∩(A\T)).card) ∧
      ((∀ u∈K, ∀ v∈K, ¬G.Adj u v) →
        ∀ u∈A\T, (cutNbrs G u∩A).card≤1 → triangleCount G u≤27) := by
  classical
  let U := A\T
  let H := U.filter (fun u => 2≤(cutNbrs G u∩A).card)
  have hUB : Disjoint U B := hAB.mono_left sdiff_subset
  have hRC : (B\K).card=12 := by rw [card_sdiff_of_subset hK,hBC,hKC]
  have hUDeg (u : V) (hu : u∈U\H) : (cutNbrs G u∩U).card≤1 := by
    obtain ⟨hu,h⟩ := mem_sdiff.mp hu
    have hn : ¬2≤(cutNbrs G u∩A).card := fun he => h (mem_filter.mpr ⟨hu,he⟩)
    have hLe := card_le_card (oddTwo_inter_le (X:=cutNbrs G u) (X':=cutNbrs G u)
      (fun _ h => h) (show U⊆A from sdiff_subset))
    omega
  have hUE : (oddEdgePairs G U).card≤12 := by
    have hc := odd_edgePairs_charge_low_degree G U H (filter_subset _ _) 1 hUDeg
    change H.card≤2 at hH
    by_cases h0 : H.card=0
    · have hEmp := card_eq_zero.mp h0
      have hM := odd_degree_one_edges_double_card_le G U
        (fun u hu => hUDeg u (mem_sdiff.mpr ⟨hu,by simp [hEmp]⟩))
      change U.card=13 at hUC
      omega
    · have hN : H.card=1 ∨ H.card=2 := by omega
      change U.card=13 at hUC
      rcases hN with h|h <;> rw [h,hUC] at hc <;> exact hc.trans (by decide)
  have hCover (v : V) :
      cutNbrs G v ⊆ ((cutNbrs G v∩A)∪(cutNbrs G v∩B))∪(cutNbrs G v\(A∪B)) := by
    intro w hw
    simp only [mem_union,mem_inter,mem_sdiff]
    by_cases hA : w∈A <;> by_cases hB : w∈B <;> tauto
  refine ⟨?_,?_,?_⟩
  · intro v hv
    let X := cutNbrs G v∩B
    let L := cutNbrs G v\(A∪B)
    have hXV : X.card≤1 := hDegR v hv
    have hD : Disjoint X U := hUB.symm.mono_left inter_subset_right
    have hC : cutNbrs G v ⊆ (X∪U)∪L := by
      intro w hw
      rcases mem_union.mp (hCover v hw) with hXY|hL
      · rcases mem_union.mp hXY with hNA|hNB
        · obtain ⟨hn,hA⟩ := mem_inter.mp hNA
          have hTn : w∉T := by
            intro hWT
            have he : v∈cutNbrs G w∩B := mem_inter.mpr
              ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hn).symm,(mem_sdiff.mp hv).1⟩
            rw [hRowT w hWT] at he
            exact (mem_sdiff.mp hv).2 he
          exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hA,hTn⟩))
        · exact mem_union_left _ (mem_union_left _ hNB)
      · exact mem_union_right _ hL
    have ht := odd_triangle_count_high_partition_cap G v X U L hD hC
      (hLow v (mem_union_right _ (mem_sdiff.mp hv).1))
    have hx := odd_edgePairs_card_le_choose G X
    have hX0 : X.card.choose 2=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hX0] at hx
    have hMix := (oddTwo_mixed_cap G X U).trans (Nat.mul_le_mul hXV hUC.le)
    omega
  · intro u hu hX hτ
    let X := cutNbrs G u∩A
    let Y := cutNbrs G u∩B
    let L := cutNbrs G u\(A∪B)
    have hD : Disjoint X Y := hAB.mono inter_subset_right inter_subset_right
    have ht := odd_triangle_count_high_partition_cap G u X Y L hD (hCover u)
      (hLow u (mem_union_left _ (mem_sdiff.mp hu).1))
    have hx := odd_edgePairs_card_le_choose G X
    have hX0 : X.card.choose 2=0 := Nat.choose_eq_zero_of_lt (by change X.card≤1 at hX; omega)
    rw [hX0] at hx
    let S := Y∩K
    have hDS (v : V) (hv : v∈Y\S) : (cutNbrs G v∩Y).card≤1 := by
      obtain ⟨hvY,hvS⟩ := mem_sdiff.mp hv
      have hvK : v∉K := fun he => hvS (mem_inter.mpr ⟨hvY,he⟩)
      exact (card_le_card (oddTwo_inter_le (fun _ h => h) (show Y⊆B from inter_subset_right))).trans
        (hDegR v (mem_sdiff.mpr ⟨(mem_inter.mp hvY).2,hvK⟩))
    have hSle : S.card≤2 := (card_le_card inter_subset_right).trans_eq hKC
    have hRsub : Y\S ⊆ B\K := by
      intro v hv
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hw).2,fun hk => hn (mem_inter.mpr ⟨hw,hk⟩)⟩
    have hRle := (card_le_card hRsub).trans_eq hRC
    rw [card_sdiff_of_subset (show S⊆Y from inter_subset_left)] at hRle
    have hYcap := odd_edgePairs_charge_low_degree G Y S inter_subset_left 1 hDS
    have hYall : Y.card≤14 := (card_le_card inter_subset_right).trans_eq hBC
    have hSub : K⊆Y := by
      by_contra hbad
      have hn : S≠K := fun he => hbad (he ▸ (show S⊆Y from inter_subset_left))
      have hSlt : S.card<K.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,hn⟩)
      rw [hKC] at hSlt
      have hChoose := Nat.choose_le_choose 2 (show S.card≤1 by omega)
      change S.card.choose 2≤0 at hChoose
      have hY13 : Y.card≤13 := by omega
      have hMix : (∑ x∈X,(cutNbrs G x∩Y).card)≤13 :=
        (oddTwo_mixed_cap G X Y).trans ((Nat.mul_le_mul hX hY13).trans_eq (by decide))
      omega
    refine ⟨fun k hk => (mem_cutNbrs.mp (mem_inter.mp (hSub hk)).1).symm,?_⟩
    by_contra h0
    have hXT : X⊆T := by
      intro v hv
      by_contra hvT
      apply h0
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,
        mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvT⟩⟩⟩
    have hMix : (∑ x∈X,(cutNbrs G x∩Y).card)≤2 := by
      calc
        _ ≤ ∑ _x∈X,2 := sum_le_sum fun x hx' => by
          have hS : cutNbrs G x∩Y ⊆ K := by
            rw [←hRowT x (hXT hx')]
            exact oddTwo_inter_le (fun _ h => h) inter_subset_right
          exact (card_le_card hS).trans_eq hKC
        _ = X.card*2 := by rw [sum_const_nat (m:=2) (fun _ _ => rfl)]
        _ ≤ 2 := by change X.card≤1 at hX; omega
    have hChoose := Nat.choose_le_choose 2 hSle
    change S.card.choose 2≤1 at hChoose
    omega
  · intro hN u hu hx
    let X := cutNbrs G u∩A
    let Y := cutNbrs G u∩B
    have ht := odd_triangle_count_high_partition_cap G u X Y (cutNbrs G u\(A∪B))
      (hAB.mono inter_subset_right inter_subset_right) (hCover u)
      (hLow u (mem_union_left _ (mem_sdiff.mp hu).1))
    have hxE := odd_edgePairs_card_le_choose G X
    rw [Nat.choose_eq_zero_of_lt (show X.card<2 by change X.card≤1 at hx; omega)] at hxE
    have hY := oddTwo_noedge_cap G K hN Y (fun w hw =>
      (card_le_card (oddTwo_inter_le (fun _ h => h) (show Y⊆B from inter_subset_right))).trans
      (hDegR w (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hw).1).2,(mem_sdiff.mp hw).2⟩)))
    have hYC : (Y\K).card≤12 := (card_le_card
      (show Y\K⊆B\K from fun _ hw => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hw).1).2,
        (mem_sdiff.mp hw).2⟩)).trans_eq hRC
    have hYall : Y.card≤14 := (card_le_card inter_subset_right).trans_eq hBC
    have hMix := (oddTwo_mixed_cap G X Y).trans (Nat.mul_le_mul hx hYall)
    omega
#print axioms oddTwoIdentical_triangle_caps

/-- If retaining k pays for one extra old-row loss where needed, the size-three replacement works. -/
theorem oddTwoIdentical_retain (G : SimpleGraph V) (B P : Finset V) (k : V)
    (hk : k∈B) (hPB : Disjoint B P) (hPC : P.card=3)
    (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    (hOld : ∀ v∈B.erase k,
      (G.Adj v k → (cutNbrs G v∩P).card + 2 ≤ ((cutNbrs G v)\B).card + 1) ∧
      (¬G.Adj v k → (cutNbrs G v∩P).card + 2 ≤ ((cutNbrs G v)\B).card))
    (hNew : ∀ v∈P, 2≤((cutNbrs G v)\(B.erase k∪P)).card) : False := by
  classical
  let O := B.erase k∪P
  have hCard : O.card=B.card+2 := by
    dsimp [O]
    rw [card_union_of_disjoint (hPB.mono_left (erase_subset _ _)),card_erase_of_mem hk,hPC]
    have h := card_pos.mpr ⟨k,hk⟩
    omega
  apply hF
  refine ⟨O,?_,by omega⟩
  intro v hv
  have hUseful : 2≤((cutNbrs G v)\O).card := by
    rcases mem_union.mp hv with hvB|hvP
    · let N := cutNbrs G v\B
      have hNI : N∩P=cutNbrs G v∩P := by
        ext x
        simp only [N,mem_inter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,fun he => Finset.disjoint_left.mp hPB he h.2⟩,h.2⟩⟩
      have hS := card_sdiff_add_card_inter N P
      rw [hNI] at hS
      have hLE : N\P ⊆ cutNbrs G v\O := by
        intro x hx
        obtain ⟨hxN,hxB⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
        exact mem_sdiff.mpr ⟨hxN,fun he => (mem_union.mp he).elim
          (fun h => hxB (mem_erase.mp h).2) (fun h => (mem_sdiff.mp hx).2 h)⟩
      by_cases he : G.Adj v k
      · have hO := (hOld v hvB).1 he
        change _ ≤ N.card + 1 at hO
        have hkO : k∉O := fun h => (mem_union.mp h).elim (fun h => (mem_erase.mp h).1 rfl)
          (fun h => Finset.disjoint_left.mp hPB hk h)
        have hAdd : insert k (N\P) ⊆ cutNbrs G v\O := by
          intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr he,hkO⟩
          · exact hLE hx
        have hCardAdd := card_le_card hAdd
        rw [card_insert_of_notMem (show k∉N\P from fun h =>
          (mem_sdiff.mp (mem_sdiff.mp h).1).2 hk)] at hCardAdd
        omega
      · have hO := (hOld v hvB).2 he
        change _ ≤ N.card at hO
        have hCardLE := card_le_card hLE
        omega
    · exact hNew v hvP
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1<((cutNbrs G v)\O).card)
  exact ⟨x,y,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2,hxy,
    mem_cutNbrs.mp (mem_sdiff.mp hx).1,mem_cutNbrs.mp (mem_sdiff.mp hy).1⟩

#print axioms oddTwoIdentical_retain

/-- Actual graph exclusion from the two tied rows and the disjoint low-triangle budget. -/
theorem oddTwoIdentical_graph (G : SimpleGraph V) (A B : Finset V)
    {p q s t y z : V}
    (hAB : Disjoint A B) (hAC : A.card=15) (hBC : B.card=14)
    (hp : p∈A) (hq : q∈A) (hpq : p≠q)
    (hs : s∈A\{p,q}) (ht : t∈A\{p,q}) (hst : s≠t)
    (hy : y∈B) (hz : z∈B) (hyz : y≠z)
    (hNp : cutNbrs G p=insert q (insert s {y,z}))
    (hNq : cutNbrs G q=insert p (insert t {y,z}))
    (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    (hRow : ∀ v∈B, 3≤((cutNbrs G v)\B).card)
    (hR : ∀ v∈B\{y,z}, (cutNbrs G v∩B).card≤1)
    (hRowLight : ∀ v∈B, ((cutNbrs G v)\B).card=3 → triangleCount G v≤15)
    (hLow : ∀ v∈A∪B, ∑ l∈(cutNbrs G v\(A∪B)), ((cutNbrs G l).card-1)≤1)
    (hInj : Set.InjOn (triangleCount G) ((A∪B : Finset V) : Set V))
    (hNeed : 4≤((A∪B).filter (fun v => 26<triangleCount G v)).card) : False := by
  classical
  let T : Finset V := {p,q}
  let K : Finset V := {y,z}
  let U := A\T
  let H := U.filter (fun u => 2≤(cutNbrs G u∩A).card)
  let J := K.filter (fun w => ((cutNbrs G w)\B).card=3)
  have hT : T⊆A := by intro v hv; simp only [T,mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  have hK : K⊆B := by intro v hv; simp only [K,mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption
  have hTC : T.card=2 := by simp [T,hpq]
  have hKC : K.card=2 := by simp [K,hyz]
  have hUC : U.card=13 := by dsimp [U]; rw [card_sdiff_of_subset hT,hAC,hTC]
  have hNotB (v : V) (hv : v∈A) : v∉B := fun he => Finset.disjoint_left.mp hAB hv he
  have hRowPair (v : V) (hv : v∈T) : cutNbrs G v∩B=K := by
    have hNE (w : V) (hw : w∈A) : insert w K∩B=K := by
      ext a
      simp only [mem_inter,mem_insert]
      exact ⟨fun ⟨h,hB'⟩ => h.elim (fun he => (hNotB w hw (he ▸ hB')).elim) id,
        fun ha => ⟨Or.inr ha,hK ha⟩⟩
    simp only [T,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · rw [hNp,show (insert q (insert s K))∩B=insert q K∩B from by
        ext a
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨h,hB'⟩
          rcases h with h|h|h
          · exact ⟨Or.inl h,hB'⟩
          · exact (hNotB s (mem_sdiff.mp hs).1 (h ▸ hB')).elim
          · exact ⟨Or.inr h,hB'⟩
        · tauto, hNE q hq]
    · rw [hNq,show (insert p (insert t K))∩B=insert p K∩B from by
        ext a
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨h,hB'⟩
          rcases h with h|h|h
          · exact ⟨Or.inl h,hB'⟩
          · exact (hNotB t (mem_sdiff.mp ht).1 (h ▸ hB')).elim
          · exact ⟨Or.inr h,hB'⟩
        · tauto, hNE p hp]
  have hCap (w : V) (hw : w∈J) : (cutNbrs G w∩U).card≤1 := by
    obtain ⟨hwK,hw3⟩ := mem_filter.mp hw
    have hBT := hAB.symm.mono_right hT
    have hBU := hAB.symm.mono_right (show U⊆A from sdiff_subset)
    have hUT : Disjoint U T := sdiff_disjoint
    have hSub : T⊆cutNbrs G w∩T := by
      intro a ha
      have he : w∈cutNbrs G a∩B := (hRowPair a ha).symm ▸ hwK
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_inter.mp he).1).symm,ha⟩
    have ho := odd_row_three_U_capacity G B U T hBU hBT hUT hw3
    have hLe := card_le_card hSub
    omega
  have hBuild (a b u : V) (ha : a∈A) (hb : b∈A) (hau : a≠u)
      (hab : a≠b) (hbu : b≠u) (hu : u∈H) (hua : ¬G.Adj a u)
      (hABadj : G.Adj a b) (hBA : ∃ d∈A, d≠a ∧ d≠u ∧ d≠b ∧ G.Adj a d)
      (hRowA : cutNbrs G a∩B=K) :
      ∃ w∈J, G.Adj w u := by
    obtain ⟨d,hd,hda,hdu,hdb,had⟩ := hBA
    have huA := (mem_sdiff.mp (mem_filter.mp hu).1).1
    have hFresh : ∀ v∈({a,u}:Finset V), 2≤((cutNbrs G v)\(B∪{a,u})).card := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      apply Nat.succ_le_of_lt
      apply one_lt_card.mpr
      rcases hv with rfl|rfl
      · refine ⟨b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hABadj,?_⟩,
          d,mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,?_⟩,hdb.symm⟩
        · simp [hNotB b hb,hab.symm,hbu]
        · simp [hNotB d hd,hda,hdu]
      · obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp
          (show 1<(cutNbrs G v∩A).card from (mem_filter.mp hu).2)
        have hW (w : V) (hw : w∈cutNbrs G v∩A) : w∈cutNbrs G v\(B∪{a,v}) := by
          obtain ⟨hwN,hwA⟩ := mem_inter.mp hw
          have hwU : w≠v := (mem_cutNbrs.mp hwN).ne.symm
          have hwA' : w≠a := fun he => hua ((he ▸ (mem_cutNbrs.mp hwN)).symm)
          exact mem_sdiff.mpr ⟨hwN,by simp [hNotB w hwA,hwU,hwA']⟩
        exact ⟨j,hW j hj,k,hW k hk,hjk⟩
    obtain ⟨w,hwB,hw3,hwa,hwu⟩ := oddTwoIdentical_add_pair G B hF hSize
      (hNotB a ha) (hNotB u huA) hau hRow hFresh
    have hwK : w∈K := hRowA ▸ (mem_inter.mpr ⟨mem_cutNbrs.mpr hwa.symm,hwB⟩)
    exact ⟨w,mem_filter.mpr ⟨hwK,hw3⟩,hwu⟩
  have hBranch (u : V) (hu : u∈H) : ∃ w∈J, G.Adj w u := by
    have huU := (mem_filter.mp hu).1
    have hup : u≠p := by intro he; exact (mem_sdiff.mp huU).2 (by simp [T,he])
    have huq : u≠q := by intro he; exact (mem_sdiff.mp huU).2 (by simp [T,he])
    have hsT := (mem_sdiff.mp hs).2
    have htT := (mem_sdiff.mp ht).2
    have hsp : s≠p := fun he => hsT (by simp [he])
    have hsq : s≠q := fun he => hsT (by simp [he])
    have htp : t≠p := fun he => htT (by simp [he])
    have htq : t≠q := fun he => htT (by simp [he])
    have huY : u≠y := fun he => hNotB u (mem_sdiff.mp huU).1 (he.symm ▸ hy)
    have huZ : u≠z := fun he => hNotB u (mem_sdiff.mp huU).1 (he.symm ▸ hz)
    by_cases hus : u=s
    · have hut : u≠t := hus.trans_ne hst
      have hMiss : ¬ G.Adj q u := by rw [←mem_cutNbrs,hNq]; simp [hup,hut,huY,huZ]
      have hqp : G.Adj q p := by rw [←mem_cutNbrs,hNq]; simp
      have hqt : G.Adj q t := by rw [←mem_cutNbrs,hNq]; simp
      exact hBuild q p u hq hp huq.symm hpq.symm hup.symm hu hMiss hqp
        ⟨t,(mem_sdiff.mp ht).1,htq,hut.symm,htp,hqt⟩ (hRowPair q (by simp [T]))
    · have hMiss : ¬ G.Adj p u := by rw [←mem_cutNbrs,hNp]; simp [huq,hus,huY,huZ]
      have hpqAdj : G.Adj p q := by rw [←mem_cutNbrs,hNp]; simp
      have hps : G.Adj p s := by rw [←mem_cutNbrs,hNp]; simp
      exact hBuild p q u hp hq hup.symm hpq huq.symm hu hMiss hpqAdj
        ⟨s,(mem_sdiff.mp hs).1,hsp,Ne.symm hus,hsq,hps⟩ (hRowPair p (by simp [T]))
  have hHJ : H.card≤J.card := by
    calc
      _ ≤ ∑ w∈J,(cutNbrs G w∩H).card := odd_cover_card_le_incidence G J H hBranch
      _ ≤ ∑ _w∈J,1 := sum_le_sum fun w hw =>
        (card_le_card (oddTwo_inter_le (fun _ h => h) (show H⊆U from filter_subset _ _))).trans (hCap w hw)
      _ = _ := by simp
  have hJC := (card_le_card (show J⊆K from filter_subset _ _)).trans_eq hKC
  obtain ⟨hLR,hHeavy,hNoEdge⟩ := oddTwoIdentical_triangle_caps G A B T K hAB hK hKC hBC hUC
    hRowPair hR hLow (hHJ.trans hJC)
  apply oddTwoIdentical_aggregate G A B T K H J (filter_subset _ _) hKC
    ?_ hLR (fun v hv => (hRowLight v (hK (mem_filter.mp hv).1) (mem_filter.mp hv).2).trans (by decide))
    hCap hBranch ?_ ?_ hInj hNeed
  · intro v hv
    simp only [T,mem_insert,mem_singleton] at hv
    have hBound (a b : V) : (insert a (insert b K)).card ≤ 4 := by
      have h1 := card_insert_le (a:=a) (s:=insert b K)
      have h2 := card_insert_le (a:=b) (s:=K)
      omega
    have hDP : (cutNbrs G p).card≤4 := hNp.symm ▸ hBound q s
    have hDQ : (cutNbrs G q).card≤4 := hNq.symm ▸ hBound p t
    rcases hv with h|h
    · exact h.symm ▸ (triangleCount_le_choose_cutNbrs G p).trans ((Nat.choose_le_choose 2 hDP).trans (by decide : (4:ℕ).choose 2≤26))
    · exact h.symm ▸ (triangleCount_le_choose_cutNbrs G q).trans ((Nat.choose_le_choose 2 hDQ).trans (by decide : (4:ℕ).choose 2≤26))
  · intro v hv hτ
    exact (hHeavy v (mem_sdiff.mp hv).1 (by
      by_contra hn
      apply (mem_sdiff.mp hv).2
      exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,by omega⟩) hτ).1
  · intro hE u hu
    have hX : (cutNbrs G u∩A).card≤1 := by
      by_contra hn
      have he : u∈H := mem_filter.mpr ⟨hu,by omega⟩
      rw [hE,card_empty] at hHJ
      have hP := card_pos.mpr ⟨u,he⟩
      omega
    by_cases hyzAdj : G.Adj y z
    · suffices triangleCount G u≤26 by omega
      by_contra hn
      have hτ : 26<triangleCount G u := by omega
      obtain ⟨huK,huMate⟩ := hHeavy u hu hX hτ
      obtain ⟨m,hm⟩ := card_pos.mp huMate
      obtain ⟨hmN,hmU⟩ := mem_inter.mp hm
      have hmu : m≠u := (mem_cutNbrs.mp hmN).ne.symm
      have hsm : s≠u := by
        intro he
        have hAP : G.Adj p u := by rw [←mem_cutNbrs,hNp,←he]; simp
        have hpN : p∈cutNbrs G u∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr hAP.symm,hp⟩
        have hmA : m∈cutNbrs G u∩A := mem_inter.mpr ⟨hmN,(mem_sdiff.mp hmU).1⟩
        have hh : m≠p := by intro he; exact (mem_sdiff.mp hmU).2 (by simp [T,he])
        exact hh ((card_le_one.mp hX) m hmA p hpN)
      have htm : t≠u := by
        intro he
        have hAQ : G.Adj q u := by rw [←mem_cutNbrs,hNq,←he]; simp
        have hqN : q∈cutNbrs G u∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr hAQ.symm,hq⟩
        have hmA : m∈cutNbrs G u∩A := mem_inter.mpr ⟨hmN,(mem_sdiff.mp hmU).1⟩
        have hh : m≠q := by intro he; exact (mem_sdiff.mp hmU).2 (by simp [T,he])
        exact hh ((card_le_one.mp hX) m hmA q hqN)
      let P : Finset V := {p,q,u}
      have hup : u≠p := by intro he; exact (mem_sdiff.mp hu).2 (by simp [T,he])
      have huq : u≠q := by intro he; exact (mem_sdiff.mp hu).2 (by simp [T,he])
      have hPA : P⊆A := by
        intro a ha
        simp only [P,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact hp
        · exact hq
        · exact (mem_sdiff.mp hu).1
      have hPC : P.card=3 := by simp [P,hpq,hup.symm,huq.symm]
      apply oddTwoIdentical_retain G B P y hy (hAB.symm.mono_right hPA) hPC hF hSize
      · intro v hv
        have hvB := (mem_erase.mp hv).2
        have hvY := (mem_erase.mp hv).1
        have hl := hRow v hvB
        by_cases hvZ : v=z
        · subst v
          have hNot : z∉J := by rw [hE]; simp
          have hRow4 : 4≤((cutNbrs G z)\B).card := by
            by_contra hn
            exact hNot (mem_filter.mpr ⟨by simp [K],by omega⟩)
          have hLoss := (card_le_card (show cutNbrs G z∩P⊆P from inter_subset_right)).trans_eq hPC
          exact ⟨fun _ => by omega, fun h => (h hyzAdj.symm).elim⟩
        · have hvK : v∉K := by simp [K,hvY,hvZ]
          have hNP (a : V) (ha : a∈T) : a∉cutNbrs G v := by
            intro had
            exact hvK ((hRowPair a ha) ▸ (mem_inter.mpr
              ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp had).symm,hvB⟩))
          have hLoss : (cutNbrs G v∩P).card≤1 := by
            apply card_le_one.mpr
            intro a ha b hb
            have hU' (w : V) (hw : w∈cutNbrs G v∩P) : w=u := by
              obtain ⟨he,hw⟩ := mem_inter.mp hw
              simp only [P,mem_insert,mem_singleton] at hw
              rcases hw with h|h|h
              · exact (hNP p (by simp [T]) (h ▸ he)).elim
              · exact (hNP q (by simp [T]) (h ▸ he)).elim
              · exact h
            exact (hU' a ha).trans (hU' b hb).symm
          exact ⟨fun _ => by omega,fun _ => by omega⟩
      · intro v hv
        simp only [P,mem_insert,mem_singleton] at hv
        have hyO : y∉B.erase y∪P := by
          simp only [mem_union,mem_erase,ne_eq,not_true_eq_false,false_and,false_or]
          exact fun he => hNotB y (hPA he) hy
        have hWitness (w : V) (hw : w∈U) (hwu : w≠u) : w∉B.erase y∪P := by
          have hwT := (mem_sdiff.mp hw).2
          have hwp : w≠p := fun he => hwT (by simp [T,he])
          have hwq : w≠q := fun he => hwT (by simp [T,he])
          simp [P,hwp,hwq,hwu,hNotB w (mem_sdiff.mp hw).1]
        apply Nat.succ_le_of_lt
        apply one_lt_card.mpr
        rcases hv with rfl|rfl|rfl
        · exact ⟨y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr (by rw [←mem_cutNbrs,hNp]; simp),hyO⟩,
            s,mem_sdiff.mpr ⟨by rw [hNp]; simp,hWitness s hs hsm⟩,
            fun he => hNotB s (mem_sdiff.mp hs).1 (he ▸ hy)⟩
        · exact ⟨y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr (by rw [←mem_cutNbrs,hNq]; simp),hyO⟩,
            t,mem_sdiff.mpr ⟨by rw [hNq]; simp,hWitness t ht htm⟩,
            fun he => hNotB t (mem_sdiff.mp ht).1 (he ▸ hy)⟩
        · exact ⟨y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr (huK y (by simp [K])).symm,hyO⟩,
            m,mem_sdiff.mpr ⟨hmN,hWitness m hmU hmu⟩,
            fun he => hNotB m (mem_sdiff.mp hmU).1 (he ▸ hy)⟩
    · apply hNoEdge ?_ u hu hX
      intro a ha b hb
      simp only [K,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact G.irrefl
      · exact hyzAdj
      · exact fun h => hyzAdj h.symm
      · exact G.irrefl
#print axioms oddTwoIdentical_graph

/-- In the canonical disjoint-split branch, two tied fragiles and no ordinary
fragile cannot have identical smaller-side crossing rows. -/
theorem odd_order33_t31_h29_two_tied_no_ordinary_distinct_rows
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=31) (hh : (highVertices G).card=29)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c) (q : Bool)
    (hLarge : (highSide G c q).card=15)
    (x y l : Fin 3 → V) (hx : Function.Injective x) (hy : Function.Injective y) (hl : Function.Injective l)
    (hxSide : ∀ i, x i ∈ highSide G c q) (hySide : ∀ i, y i ∈ highSide G c (!q))
    (hL : ∀ i, cutNbrs G (l i)={x i,y i})
    (hD : ((oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)).card=2)
    (hNoOrd : ∀ v∈oddEffectiveFragile G c q ∪ oddEffectiveFragile G c (!q),
      (cutNbrs G v).card≠3)
    {p r : V}
    (hp : p∈(oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4))
    (hr : r∈(oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4))
    (hpr : p≠r) :
    cutNbrs G p∩highSide G c (!q) ≠ cutNbrs G r∩highSide G c (!q) := by
  classical
  intro hEq
  let A := highSide G c q
  let B := highSide G c (!q)
  let D := (oddEffectiveFragile G c q).filter (fun v => (cutNbrs G v).card=4)
  let K := cutNbrs G p∩B
  have hEq' : K=cutNbrs G r∩B := hEq
  have hAB : Disjoint A B := highSides_disjoint G c q
  have hABun : A∪B=highVertices G := highSides_union G c q
  have hA : A.card=15 := hLarge
  have hSum := highSide_card_add G c q
  change A.card+B.card=(highVertices G).card at hSum
  have hB : B.card=14 := by omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hpA : p∈A := (mem_filter.mp (mem_filter.mp hp).1).1
  have hrA : r∈A := (mem_filter.mp (mem_filter.mp hr).1).1
  have hDH : D⊆highVertices G := fun _ hv =>
    (highSide_mem.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
  have hDE : D={p,r} := (eq_of_subset_of_card_le
    (insert_subset hp (singleton_subset_iff.mpr hr))
    (show D.card≤({p,r}:Finset V).card by change D.card=2 at hD; simp [hD,hpr])).symm
  have hClique := (odd_large_degree_four_fragiles_clique_and_cap G c hMax q hBs hF).1
  obtain ⟨_,_,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨⟨leaf,leafNbr,hLeaf,hCov⟩,hLow⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q x y l hx hy hl hxSide hySide hL
  have hLP (i : Fin 3) : l i∈lowTwo G := by
    have hne : x i≠y i := fun he => Finset.disjoint_left.mp hAB (he ▸ hxSide i) (hySide i)
    rw [mem_lowTwo,hL i]
    simp [hne]
  have hColors (i : Fin 3) : c (x i)≠c (y i) := by
    rw [(highSide_mem.mp (hxSide i)).2,(highSide_mem.mp (hySide i)).2]
    cases q <;> decide
  have hNhigh (v : V) (hv : v∈D) : cutNbrs G v⊆A∪B := by
    have hAvoid := odd_degree_four_fragile_avoids_pendant_and_split_lows G c hMax q
      (mem_filter.mp hv).1 (mem_filter.mp hv).2
    intro w hw
    rcases hCov w with h|⟨i,rfl⟩|hZ
    · rwa [hABun]
    · exact (hAvoid.2.2 (l i) (hLP i) (x i) (y i) (hL i) (hColors i) (mem_cutNbrs.mp hw)).elim
    · rw [hZ] at hw
      have hzv := mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
      rw [hLeaf,mem_singleton] at hzv
      exact (hAvoid.2.1 ⟨leaf,hzv.symm ▸ hLeaf⟩).elim
  have hIrow (v : V) (hv : v∈D) : (cutNbrs G v∩A).card=2 := by
    have hDeg := (mem_filter.mp hv).2
    have hRow := (mem_filter.mp (mem_filter.mp hv).1).2
    change ((cutNbrs G v)\A).card=2 at hRow
    have hC := card_sdiff_add_card_inter (cutNbrs G v) A
    omega
  have hNsplit (v : V) (hv : v∈D) : cutNbrs G v=(cutNbrs G v∩A)∪(cutNbrs G v∩B) := by
    rw [←Finset.inter_union_distrib_left]
    exact (inter_eq_left.mpr (hNhigh v hv)).symm
  have hJrow (v : V) (hv : v∈D) : (cutNbrs G v∩B).card=2 := by
    have h := congrArg Finset.card (hNsplit v hv)
    rw [card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right),hIrow v hv,
      (mem_filter.mp hv).2] at h
    omega
  have hPA : G.Adj p r := hClique (mem_coe.mpr hp) (mem_coe.mpr hr) hpr
  have hSideMate (v w : V) (hv : v∈D) (hw : w∈A) (had : G.Adj v w) :
      ∃ a∈A, a≠v ∧ a≠w ∧ cutNbrs G v∩A={w,a} := by
    let I := cutNbrs G v∩A
    have hwI : w∈I := mem_inter.mpr ⟨mem_cutNbrs.mpr had,hw⟩
    have hIC : I.card=2 := hIrow v hv
    have hRem : (I.erase w).card=1 := by rw [card_erase_of_mem hwI,hIC]
    obtain ⟨a,he⟩ := card_eq_one.mp hRem
    have ha : a∈I.erase w := by rw [he]; simp
    obtain ⟨haw,haI⟩ := mem_erase.mp ha
    obtain ⟨haN,haA⟩ := mem_inter.mp haI
    have hAV : a≠v := (mem_cutNbrs.mp haN).ne.symm
    refine ⟨a,haA,hAV,haw,?_⟩
    exact (eq_of_subset_of_card_le (insert_subset hwI (singleton_subset_iff.mpr haI))
      (by rw [hIC]; simp [haw.symm])).symm
  obtain ⟨s,hsA,hsp,hsr,hSp⟩ := hSideMate p r hp hrA hPA
  obtain ⟨t,htA,htr,htp,hTr⟩ := hSideMate r p hr hpA hPA.symm
  have hKC : K.card=2 := hJrow p hp
  obtain ⟨a,b,hab,hK⟩ := card_eq_two.mp hKC
  have haB : a∈B := inter_subset_right (hK.symm ▸ (by simp : a∈({a,b}:Finset V)))
  have hbB : b∈B := inter_subset_right (hK.symm ▸ (by simp : b∈({a,b}:Finset V)))
  have hpN : cutNbrs G p=insert r (insert s {a,b}) := by
    rw [hNsplit p hp,hSp,show cutNbrs G p∩B=K from rfl,hK]
    ext w
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hrN : cutNbrs G r=insert p (insert t {a,b}) := by
    rw [hNsplit r hr,hTr,←hEq',hK]
    ext w
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hst : s≠t := by
    intro he
    have hTwin : triangleCount G p=triangleCount G r := by
      apply odd_closed_twins_triangleCount G p r hpr
      intro w hwp hwr
      rw [←mem_cutNbrs,←mem_cutNbrs,hpN,hrN,he]
      simp [hwp,hwr]
    exact hpr (hInj (hDH hp) (hDH hr) hTwin)
  have hFA : oddEffectiveFragile G c q=D := by
    ext v
    constructor
    · intro hv
      have hD3 := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hv).1).1
      have hD4 := odd_fragile_degree_at_most_four G c hMax q hv
      have hNot3 := hNoOrd v (mem_union_left _ hv)
      exact mem_filter.mpr ⟨hv,by omega⟩
    · exact fun hv => (mem_filter.mp hv).1
  have hFB : oddEffectiveFragile G c (!q)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hNoOrd v (mem_union_right _ hv) (odd_small_fragile_degree_three G c hMax q hAs hF hv)
  have hOmit (S : Finset V) (hS : CanOmit G S) (v : V) (hv : v∈S) :
      2≤((cutNbrs G v)\S).card := by
    obtain ⟨j,k,hj,hk,hjk,hvj,hvk⟩ := hS v hv
    exact one_lt_card.mpr ⟨j,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvj,hj⟩,
      k,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvk,hk⟩,hjk⟩
  have hAR : CanOmit G A := highSide_omit G c hMax q
  have hBR : CanOmit G B := highSide_omit G c hMax (!q)
  have hSmallRows (v : V) (hv : v∈B) : 3≤((cutNbrs G v)\B).card := by
    have hlo := hOmit B hBR v hv
    have hne : ((cutNbrs G v)\B).card≠2 := by
      intro h
      have he : v∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hv,h⟩
      rw [hFB] at he
      exact notMem_empty v he
    omega
  have hOutsideMatch (v : V) (hv : v∈B\{a,b}) : (cutNbrs G v∩B).card≤1 := by
    obtain ⟨hvB,hvK⟩ := mem_sdiff.mp hv
    have hNotA (u : V) (hu : u∈B) : u∉A := fun h => Finset.disjoint_left.mp hAB h hu
    by_contra hbad
    obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (Nat.lt_of_not_ge hbad)
    obtain ⟨hjN,hjB⟩ := mem_inter.mp hj
    obtain ⟨hkN,hkB⟩ := mem_inter.mp hk
    refine odd_regular_add_one_failure G A hAR hF hAs (hNotA v hvB) (hNotA j hjB) (hNotA k hkB)
      (mem_cutNbrs.mp hjN).ne.symm (mem_cutNbrs.mp hkN).ne.symm hjk
      (mem_cutNbrs.mp hjN) (mem_cutNbrs.mp hkN) ?_
    intro w hw had
    have hLo := hOmit A hAR w hw
    have hN : ((cutNbrs G w)\A).card≠2 := by
      intro he
      have hf : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,he⟩
      rw [hFA,hDE] at hf
      simp only [mem_insert,mem_singleton] at hf
      have hV : v∈cutNbrs G w∩B := mem_inter.mpr ⟨mem_cutNbrs.mpr had,hvB⟩
      rcases hf with hf|hf
      · rw [hf,show cutNbrs G p∩B=K from rfl,hK] at hV
        exact hvK hV
      · rw [hf,←hEq',hK] at hV
        exact hvK hV
    omega
  apply oddTwoIdentical_graph G A B hAB hA hB hpA hrA hpr
    (mem_sdiff.mpr ⟨hsA,by simp [hsp,hsr]⟩)
    (mem_sdiff.mpr ⟨htA,by simp [htp,htr]⟩) hst haB hbB hab hpN hrN hF hBs
    hSmallRows hOutsideMatch (fun _ hv h => odd_row_three_effective_triangle_cap G c hMax (!q) hv h) ?_ ?_ ?_
  · simpa only [hABun] using hLow
  · simpa only [hABun] using hInj
  · simpa only [hABun] using odd_order33_t31_h29_heavy_card G hShape hn ht hh 26
#print axioms odd_order33_t31_h29_two_tied_no_ordinary_distinct_rows
end Wowii384b.Kernel
