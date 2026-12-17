import MaxCutAnyLeaf33
import CanonicalCountOne33
import Order32ResidualFinal
namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Distinct natural values in a finite vertex set cannot mostly fit in a short interval. -/
theorem card_le_interval_plus_exceptions (P E : Finset V) (f : V → ℕ) (lo hi : ℕ)
    (hinj : Set.InjOn f (P : Set V)) (hlo : ∀ v ∈ P, lo ≤ f v)
    (hcap : ∀ v ∈ P, v ∉ E → f v ≤ hi) :
    P.card ≤ hi+1-lo + E.card := by
  classical
  have hSub : P.image f ⊆ Finset.Icc lo hi ∪ E.image f := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    by_cases he : v ∈ E
    · exact mem_union_right _ (mem_image.mpr ⟨v,he,rfl⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨hlo _ hv,hcap _ hv he⟩)
  have hh := (card_le_card hSub).trans (card_union_le _ _)
  rw [card_image_of_injOn hinj, Nat.card_Icc] at hh
  exact hh.trans (Nat.add_le_add_left card_image_le _)

#print axioms card_le_interval_plus_exceptions

/-- Retaining one vertex of an omitted set lets us omit two new vertices if
each candidate has a common retained neighbor and a parent outside the
candidate set, and the possible degree-three obstructions don't cover all pairs. -/
theorem omit_swap_safe_pair_of_forbidden (G : SimpleGraph V) (A R : Finset V) (x : V) (hx : x ∈ A)
    (F : Finset (Finset V)) (hAR : Disjoint A R)
    (hBudget : ((A.erase x).filter (fun w => ((cutNbrs G w) \ A).card=3)).card*3 +
      F.card < R.card.choose 2)
    (hN : ∀ w ∈ A.erase x, 3 ≤ ((cutNbrs G w) \ A).card ∨
      (2 ≤ ((cutNbrs G w) \ A).card ∧ Disjoint ((cutNbrs G w) \ A) R))
    (hxR : ∀ r ∈ R, G.Adj r x)
    (hParent : ∀ P ∈ R.powersetCard 2, P ∉ F →
      ∀ r ∈ P, ∃ p, p ∉ A ∧ p ∉ P ∧ G.Adj r p) :
    ∃ S : Finset V, CanOmit G S ∧ S.card = A.card+1 := by
  classical
  let N := fun w => cutNbrs G w \ A
  let C := (A.erase x).filter (fun w => (N w).card=3)
  let bad := fun w => (N w).powersetCard 2
  let B := C.biUnion bad ∪ F
  have hRaw : (C.biUnion bad).card ≤ C.card*3 := by
    calc
      (C.biUnion bad).card ≤ ∑ w ∈ C, (bad w).card := card_biUnion_le
      _ = C.card*3 := sum_const_nat (fun w hw => by
        have he := (mem_filter.mp hw).2
        simp [bad,card_powersetCard,he])
  have hB : B.card ≤ C.card*3+F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right hRaw _)
  have hNo : ¬R.powersetCard 2 ⊆ B := by
    intro h
    have hh := card_le_card h
    rw [card_powersetCard] at hh
    change C.card*3+F.card < R.card.choose 2 at hBudget
    omega
  obtain ⟨P,hRP,hNot⟩ := Finset.not_subset.mp hNo
  obtain ⟨hPR,hP⟩ := mem_powersetCard.mp hRP
  have hNF : P ∉ F := fun hh => hNot (mem_union_right _ hh)
  let S := A.erase x ∪ P
  have hAP : Disjoint (A.erase x) P := hAR.mono (erase_subset _ _) hPR
  have hCardA : 0 < A.card := card_pos.mpr ⟨x,hx⟩
  have hCardS : S.card = A.card+1 := by
    dsimp [S]
    rw [card_union_of_disjoint hAP,card_erase_of_mem hx,hP]
    omega
  refine ⟨S,?_,hCardS⟩
  intro w hw
  rcases mem_union.mp hw with hW | hW
  · have hLeft : 1 < ((N w) \ P).card := by
      rw [card_sdiff, inter_comm P]
      have hInter : ((N w) ∩ P).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hP
      rcases hN w hW with hW3 | ⟨hW2,hDis⟩
      · change 3 ≤ (N w).card at hW3
        by_cases hEq : (N w).card=3
        · have hInter1 : ((N w) ∩ P).card ≤ 1 := by
            by_contra hn
            have he : N w ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
            have hSub : P ⊆ N w := he ▸ inter_subset_left
            have hbad' : P ∈ bad w := mem_powersetCard.mpr ⟨hSub,hP⟩
            exact hNot (mem_union_left _ (mem_biUnion.mpr
              ⟨w,mem_filter.mpr ⟨hW,hEq⟩,hbad'⟩))
          omega
        · omega
      · have hEmpty : N w ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (hDis.mono_right hPR)
        change 2 ≤ (N w).card at hW2
        rw [hEmpty,card_empty]
        omega
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hLeft
    have keep (r : V) (hr : r ∈ N w \ P) : r ∉ S ∧ G.Adj w r := by
      obtain ⟨hn,hp⟩ := mem_sdiff.mp hr
      obtain ⟨ha,hA⟩ := mem_sdiff.mp hn
      exact ⟨fun hh => (mem_union.mp hh).elim (fun hm=>hA (mem_of_mem_erase hm)) hp, mem_cutNbrs.mp ha⟩
    exact ⟨u,v,(keep _ hu).1,(keep _ hv).1,huv,(keep _ hu).2,(keep _ hv).2⟩
  · have hwR := hPR hW
    obtain ⟨p,hpA,hpR,hp⟩ := hParent P hRP hNF w hW
    have hxS : x ∉ S := by
      intro hxS
      exact (mem_union.mp hxS).elim (by simp) (fun h=>disjoint_left.mp hAR hx (hPR h))
    have hpS : p ∉ S := fun hh => (mem_union.mp hh).elim
      (fun h=>hpA (mem_of_mem_erase h)) hpR
    have hxp : x ≠ p := fun h=>hpA (h ▸ hx)
    exact ⟨x,p,hxS,hpS,hxp,hxR _ hwR,hp⟩

#print axioms omit_swap_safe_pair_of_forbidden



noncomputable def adjacentPairFamily (G : SimpleGraph V) (R : Finset V) : Finset (Finset V) := by
  classical
  exact (R.powersetCard 2).filter (fun P : Finset V => G.IsClique (P : Set V))

/-- The adjacent pairs in a set of internal maximum degree one are
pairwise disjoint, so their number is at most half the size of the set. -/
theorem adjacent_pairs_card_le_half (G : SimpleGraph V) (R : Finset V)
    (hR : ∀ r ∈ R, ((cutNbrs G r) ∩ R).card ≤ 1) :
    (adjacentPairFamily G R).card ≤ R.card/2 := by
  classical
  let F := adjacentPairFamily G R
  have hF {P : Finset V} (hp : P ∈ F) :
      P ⊆ R ∧ P.card=2 ∧ G.IsClique (P : Set V) := by
    change P ∈ (R.powersetCard 2).filter (fun P : Finset V => G.IsClique (P : Set V)) at hp
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,k⟩
  have hDis : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro P hp Q hq hPQ
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    change v ∈ P at hvP
    change v ∈ Q at hvQ
    obtain ⟨hPR,hP,hKP⟩ := hF hp
    obtain ⟨hQR,hQ,hKQ⟩ := hF hq
    have hP1 : (P.erase v).card = 1 := by rw [card_erase_of_mem hvP,hP]
    have hQ1 : (Q.erase v).card = 1 := by rw [card_erase_of_mem hvQ,hQ]
    obtain ⟨a,ha⟩ := card_eq_one.mp hP1
    obtain ⟨b,hb⟩ := card_eq_one.mp hQ1
    have haP : a ∈ P.erase v := by simp [ha]
    have hbQ : b ∈ Q.erase v := by simp [hb]
    obtain ⟨haV,haP⟩ := mem_erase.mp haP
    obtain ⟨hbV,hbQ⟩ := mem_erase.mp hbQ
    have haN : a ∈ cutNbrs G v ∩ R := mem_inter.mpr
      ⟨mem_cutNbrs.mpr (hKP hvP haP haV.symm),hPR haP⟩
    have hbN : b ∈ cutNbrs G v ∩ R := mem_inter.mpr
      ⟨mem_cutNbrs.mpr (hKQ hvQ hbQ hbV.symm),hQR hbQ⟩
    have hab := card_le_one.mp (hR v (hPR hvP)) a haN b hbN
    apply hPQ
    have he : P.erase v=Q.erase v := by rw [ha,hb,hab]
    simpa [insert_erase hvP,insert_erase hvQ] using congrArg (insert v) he
  have hSub : F.biUnion id ⊆ R := biUnion_subset.mpr (fun _ h => (hF h).1)
  have hC := card_le_card hSub
  rw [card_biUnion hDis] at hC
  change (∑ P ∈ F, P.card) ≤ R.card at hC
  rw [sum_const_nat (fun P hp => (hF hp).2.1)] at hC
  change F.card ≤ R.card/2
  omega

/-- A distance-two omission exchange: each new vertex is adjacent to the
retained x and to at least one neighbor outside A. Avoiding the matching
pairs in R keeps the latter neighbor retained. -/
theorem omit_swap_safe_pair_degree_one (G : SimpleGraph V) (A R : Finset V) (x : V)
    (hx : x ∈ A) (hAR : Disjoint A R)
    (hBudget : ((A.erase x).filter (fun w => ((cutNbrs G w) \ A).card=3)).card*3 +
      R.card/2 < R.card.choose 2)
    (hN : ∀ w ∈ A.erase x, 3 ≤ ((cutNbrs G w) \ A).card ∨
       (2 ≤ ((cutNbrs G w) \ A).card ∧ Disjoint ((cutNbrs G w) \ A) R))
    (hxR : ∀ r ∈ R, G.Adj r x)
    (hDeg : ∀ r ∈ R, ((cutNbrs G r) ∩ R).card ≤ 1)
    (hParent : ∀ r ∈ R, ∃ p, p ∉ A ∧ G.Adj r p) :
    ∃ S : Finset V, CanOmit G S ∧ S.card = A.card+1 := by
  classical
  let F := adjacentPairFamily G R
  have hF : F.card ≤ R.card/2 := adjacent_pairs_card_le_half G R hDeg
  apply omit_swap_safe_pair_of_forbidden G A R x hx F hAR (by omega) hN hxR
  intro P hP hNF r hr
  obtain ⟨hPR,hPc⟩ := mem_powersetCard.mp hP
  obtain ⟨p,hpA,hp⟩ := hParent r (hPR hr)
  refine ⟨p,hpA,?_,hp⟩
  intro hpP
  apply hNF
  have hSub : ({r,p} : Finset V) ⊆ P := insert_subset hr (singleton_subset_iff.mpr hpP)
  have he : ({r,p} : Finset V) = P := eq_of_subset_of_card_le hSub (by simp [hPc,hp.ne])
  change P ∈ (R.powersetCard 2).filter (fun P : Finset V => G.IsClique (P : Set V))
  apply mem_filter.mpr
  refine ⟨hP,?_⟩
  rw [← he]
  intro u hu v hv hUV
  simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · contradiction
  · exact hp
  · exact hp.symm
  · contradiction

#print axioms adjacent_pairs_card_le_half
#print axioms omit_swap_safe_pair_degree_one

theorem triangleCount_eq_of_twins_on (G : SimpleGraph V) (U : Finset V) {a b : V}
    (hN : ∀ x∈U, x ≠ a → x ≠ b → (G.Adj a x ↔ G.Adj b x))
    (hCover : ∀ v, v=a ∨ v=b → ∀ T ∈ triangleFamily G v, T ⊆ U) :
    triangleCount G a = triangleCount G b := by
  classical
  let e : V ≃ V := Equiv.swap a b
  have eAdj (x y : V) (hxU : x∈U) (hyU : y∈U) : G.Adj (e x) (e y) ↔ G.Adj x y := by
    by_cases hx : x = a
    · subst x
      by_cases hy : y = a
      · subst y
        simp
      by_cases hy' : y = b
      · subst y
        simpa [e] using (show G.Adj b a ↔ G.Adj a b from ⟨fun h=>h.symm,fun h=>h.symm⟩)
      simpa [e, Equiv.swap_apply_of_ne_of_ne hy hy'] using (hN y hyU hy hy').symm
    by_cases hx' : x = b
    · subst x
      by_cases hy : y = a
      · subst y
        simpa [e] using (show G.Adj a b ↔ G.Adj b a from ⟨fun h=>h.symm,fun h=>h.symm⟩)
      by_cases hy' : y = b
      · subst y
        simp
      simpa [e, Equiv.swap_apply_of_ne_of_ne hy hy'] using hN y hyU hy hy'
    rw [show e x = x from Equiv.swap_apply_of_ne_of_ne hx hx']
    by_cases hy : y = a
    · subst y
      simpa [e, SimpleGraph.adj_comm G x] using (hN x hxU hx hx').symm
    by_cases hy' : y = b
    · subst y
      simpa [e, SimpleGraph.adj_comm G x] using hN x hxU hx hx'
    rw [show e y = y from Equiv.swap_apply_of_ne_of_ne hy hy']
  have mapT {u v : V} (huAB : u=a ∨ u=b) (hev : e u = v) (T : Finset V) :
      T ∈ triangleFamily G u → T.map e.toEmbedding ∈ triangleFamily G v := by
    intro h
    obtain ⟨hT,hu⟩ := mem_triangleFamily.mp h
    refine mem_triangleFamily.mpr ⟨⟨?_, by simpa using hT.card_eq⟩,?_⟩
    · intro x hx y hy hxy
      obtain ⟨x',hx',rfl⟩ := mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := mem_map.mp hy
      exact (eAdj _ _ (hCover u huAB T h hx') (hCover u huAB T h hy')).mpr (hT.isClique hx' hy' (fun h=>hxy (congrArg e h)))
    · exact mem_map.mpr ⟨u,hu,hev⟩
  rw [← triangleFamily_card, ← triangleFamily_card]
  apply Nat.le_antisymm
  · apply card_le_card_of_injOn (fun T : Finset V => T.map e.toEmbedding)
    · exact mapT (Or.inl rfl) (by simp [e])
    · intro x hx y hy he
      exact map_injective _ he
  · apply card_le_card_of_injOn (fun T : Finset V => T.map e.toEmbedding)
    · exact mapT (Or.inr rfl) (by simp [e])
    · intro x hx y hy he
      exact map_injective _ he


#print axioms triangleCount_eq_of_twins_on

/-- In a split with at most one neighbor in A, decompose triangles into
B-neighbor pairs and common neighbors with the unique A-neighbor. -/
theorem triangleCount_le_pairs_add_of_common_bound (G : SimpleGraph V)
    (A B : Finset V) (x : V) (k : ℕ)
    (hCover : ∀ T ∈ triangleFamily G x, T.erase x ⊆ A ∪ B)
    (hA : ((cutNbrs G x) ∩ A).card ≤ 1)
    (hCommon : ∀ a ∈ A, G.Adj x a → ((cutNbrs G x ∩ cutNbrs G a) ∩ B).card ≤ k) :
    triangleCount G x ≤ (adjacentPairFamily G (cutNbrs G x ∩ B)).card + k := by
  classical
  let U := triangleFamily G x
  let X := U.filter (fun T => T.erase x ⊆ B)
  let Y := U.filter (fun T => ¬ T.erase x ⊆ B)
  have hSum : X.card+Y.card=triangleCount G x := by
    rw [←triangleFamily_card]
    exact card_filter_add_card_filter_not _
  have hNbr {T : Finset V} (hT : T ∈ U) :
      T.erase x ⊆ cutNbrs G x := by
    intro v hv
    obtain ⟨hC,hx⟩ := mem_triangleFamily.mp hT
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    exact mem_cutNbrs.mpr (hC.isClique hx hm hne.symm)
  have hPair {T : Finset V} (hT : T ∈ U) :
      (T.erase x).card=2 := by
    obtain ⟨hC,hx⟩ := mem_triangleFamily.mp hT
    rw [card_erase_of_mem hx,hC.card_eq]
  have hInj : Set.InjOn (fun T : Finset V => T.erase x) (U : Set (Finset V)) := by
    intro P hp Q hq hPQ
    have h := congrArg (insert x) hPQ
    rwa [insert_erase (mem_triangleFamily.mp hp).2,insert_erase (mem_triangleFamily.mp hq).2] at h
  have hX : X.card ≤ (adjacentPairFamily G (cutNbrs G x ∩ B)).card := by
    apply card_le_card_of_injOn (fun T : Finset V => T.erase x) ?_
      (hInj.mono (fun _ h=> (mem_filter.mp h).1))
    intro T hT
    obtain ⟨hU,hB⟩ := mem_filter.mp hT
    change T.erase x ∈ ((cutNbrs G x ∩ B).powersetCard 2).filter (fun P : Finset V => G.IsClique (P : Set V))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hPair hU⟩,?_⟩
    · exact fun r hr => mem_inter.mpr ⟨hNbr hU hr,hB hr⟩
    · intro a ha b hb hne
      exact (mem_triangleFamily.mp hU).1.isClique (mem_of_mem_erase ha) (mem_of_mem_erase hb) hne
  have hY : Y.card ≤ k := by
    by_cases hNE : Y.Nonempty
    · obtain ⟨T,hT⟩ := hNE
      obtain ⟨hUT,hNT⟩ := mem_filter.mp hT
      obtain ⟨a,haT,haB⟩ := Finset.not_subset.mp hNT
      have haA : a ∈ A := (mem_union.mp (hCover T hUT haT)).resolve_right haB
      have haN : a∈cutNbrs G x := hNbr hUT haT
      let C := (cutNbrs G x ∩ cutNbrs G a) ∩ B
      have hC : C.card ≤ k := hCommon a haA (mem_cutNbrs.mp haN)
      have hAll (P : Finset V) (hP : P ∈ Y) : a ∈ P.erase x := by
        obtain ⟨hUP,hNP⟩ := mem_filter.mp hP
        obtain ⟨a',ha'P,ha'B⟩ := Finset.not_subset.mp hNP
        have ha'A : a'∈A := (mem_union.mp (hCover P hUP ha'P)).resolve_right ha'B
        have he : a=a' := (card_le_one.mp hA) a (mem_inter.mpr ⟨haN,haA⟩)
          a' (mem_inter.mpr ⟨hNbr hUP ha'P,ha'A⟩)
        exact he.symm ▸ ha'P
      have hYY : Y.card ≤ (C.image (fun (b : V) => ({b} : Finset V))).card := by
        apply card_le_card_of_injOn (fun P : Finset V => (P.erase x).erase a)
        · intro P hp
          have hA' := hAll P hp
          obtain ⟨hUP,_⟩ := mem_filter.mp hp
          have hOne : ((P.erase x).erase a).card=1 := by rw [card_erase_of_mem hA',hPair hUP]
          obtain ⟨b,hb⟩ := card_eq_one.mp hOne
          have hbP : b ∈ (P.erase x).erase a := by simp [hb]
          obtain ⟨hbA,hbP⟩ := mem_erase.mp hbP
          have hbB : b ∈ B := by
            rcases mem_union.mp (hCover P hUP hbP) with hh | hh
            · exact (hbA ((card_le_one.mp hA) b (mem_inter.mpr ⟨hNbr hUP hbP,hh⟩)
                a (mem_inter.mpr ⟨haN,haA⟩))).elim
            · exact hh
          have hAB : G.Adj a b := (mem_triangleFamily.mp hUP).1.isClique
            (mem_of_mem_erase hA') (mem_of_mem_erase hbP) hbA.symm
          exact mem_image.mpr ⟨b,mem_inter.mpr
            ⟨mem_inter.mpr ⟨hNbr hUP hbP,mem_cutNbrs.mpr hAB⟩,hbB⟩,hb.symm⟩
        · intro P hp Q hq he
          apply hInj (mem_filter.mp hp).1 (mem_filter.mp hq).1
          have h := congrArg (insert a) he
          rwa [insert_erase (hAll P hp),insert_erase (hAll Q hq)] at h
      exact hYY.trans (card_image_le.trans hC)
    · simp [not_nonempty_iff_eq_empty.mp hNE]
  omega

#print axioms triangleCount_le_pairs_add_of_common_bound


/-- Cover all non-exceptional internal edges by distinct marked regular
endpoints; each such endpoint has at most one internal neighbor. -/
theorem adjacentPairFamily_card_le_charge (G : SimpleGraph V) (S K M : Finset V)
    (hDeg : ∀ r ∈ S, r ∉ K → ((cutNbrs G r) ∩ S).card ≤ 1)
    (hMark : ∀ r ∈ S, r ∉ K → ((cutNbrs G r) ∩ S).Nonempty → r ∈ M) :
    (adjacentPairFamily G S).card ≤ M.card+K.card.choose 2 := by
  classical
  let E := adjacentPairFamily G S
  let X := E.filter (fun P => P ⊆ K)
  let Y := E.filter (fun P => ¬ P ⊆ K)
  have hSum : X.card+Y.card=E.card := card_filter_add_card_filter_not _
  have hE {P : Finset V} (hp : P ∈ E) :
      P ⊆ S ∧ P.card=2 ∧ G.IsClique (P : Set V) := by
    change P ∈ (S.powersetCard 2).filter (fun Q : Finset V => G.IsClique (Q : Set V)) at hp
    obtain ⟨h,k⟩ := mem_filter.mp hp
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,k⟩
  have hX : X.card ≤ K.card.choose 2 := by
    rw [←card_powersetCard]
    apply card_le_card
    intro P hp
    obtain ⟨hpE,hpK⟩ := mem_filter.mp hp
    exact mem_powersetCard.mpr ⟨hpK,(hE hpE).2.1⟩
  have hPick (P : {Q // Q ∈ Y}) : ∃ r, r ∈ P.val ∧ r ∉ K :=
    Finset.not_subset.mp (mem_filter.mp P.property).2
  let f : {Q // Q ∈ Y} → V := fun P => (hPick P).choose
  have hfp (P : {Q // Q ∈ Y}) : f P ∈ P.val ∧ f P ∉ K := (hPick P).choose_spec
  have hEP (P : {Q // Q ∈ Y}) := hE (mem_filter.mp P.property).1
  have hOther (P : {Q // Q ∈ Y}) : ∃ s, P.val.erase (f P) = {s} := by
    apply card_eq_one.mp
    rw [card_erase_of_mem (hfp P).1,(hEP P).2.1]
  have hOtherN {P : {Q // Q ∈ Y}} {s : V} (hs : P.val.erase (f P) = {s}) :
      s ∈ cutNbrs G (f P) ∩ S := by
    have hh : s ∈ P.val.erase (f P) := by simp [hs]
    obtain ⟨hne,hm⟩ := mem_erase.mp hh
    exact mem_inter.mpr ⟨mem_cutNbrs.mpr ((hEP P).2.2 (hfp P).1 hm hne.symm),(hEP P).1 hm⟩
  have hY : Y.card ≤ M.card := by
    rw [←card_attach (s:=Y)]
    apply card_le_card_of_injOn f
    · intro P _
      obtain ⟨s,hs⟩ := hOther P
      exact hMark _ ((hEP P).1 (hfp P).1) (hfp P).2 ⟨s,hOtherN hs⟩
    · intro P hp Q hq he
      obtain ⟨s,hs⟩ := hOther P
      obtain ⟨t,ht⟩ := hOther Q
      have hsN := hOtherN hs
      have htN := hOtherN ht
      rw [←he] at htN
      have hst := card_le_one.mp (hDeg _ ((hEP P).1 (hfp P).1) (hfp P).2) s hsN t htN
      apply Subtype.ext
      have hErase : P.val.erase (f P)=Q.val.erase (f P) := by rw [he,←he,hs,hst,he,ht]
      have h := congrArg (insert (f P)) hErase
      have hqP : f P ∈ Q.val := he ▸ (hfp Q).1
      rwa [insert_erase (hfp P).1,insert_erase hqP] at h
  change X.card+Y.card=(adjacentPairFamily G S).card at hSum
  omega

#print axioms adjacentPairFamily_card_le_charge


/-- Add a vertex with two neighbors outside an omission if its addition
cannot lower any of the old outside-neighbor counts below two. -/
theorem canOmit_insert_of_outside (G : SimpleGraph V) (A : Finset V) {x : V}
    (hx : 2 ≤ ((cutNbrs G x) \ A).card)
    (hOld : ∀ w ∈ A, 3 ≤ ((cutNbrs G w) \ A).card ∨
      (2 ≤ ((cutNbrs G w) \ A).card ∧ x ∉ cutNbrs G w)) :
    CanOmit G (insert x A) := by
  classical
  intro v hv
  have hNei : 1<((cutNbrs G v) \ insert x A).card := by
    have he : cutNbrs G v \ insert x A=(cutNbrs G v \ A).erase x := by
      ext y
      simp [not_or, and_assoc,and_comm]
    rw [he]
    rcases mem_insert.mp hv with rfl | hv
    · have hNot : v ∉ cutNbrs G v \ A := by simp [mem_cutNbrs]
      rw [erase_eq_of_notMem hNot]
      omega
    · rcases hOld v hv with h3 | ⟨h2,hNot⟩
      · by_cases hh : x ∈ cutNbrs G v \ A
        · rw [card_erase_of_mem hh]; omega
        · rw [erase_eq_of_notMem hh]; omega
      · rw [erase_eq_of_notMem (fun hh=>hNot (mem_sdiff.mp hh).1)]
        omega
  obtain ⟨u,hu,w,hw,huv⟩ := one_lt_card.mp hNei
  exact ⟨u,w,(mem_sdiff.mp hu).2,(mem_sdiff.mp hw).2,huv,
    mem_cutNbrs.mp (mem_sdiff.mp hu).1,mem_cutNbrs.mp (mem_sdiff.mp hw).1⟩

theorem triangle_count_cover_of_single_leaf (G : SimpleGraph V)
    (z w : V) (hz : cutNbrs G z={w})
    (hlow : ∀ v, v ∉ highVertices G → v=z)
    {v : V} {T : Finset V} (hT : T ∈ triangleFamily G v) : T ⊆ highVertices G := by
  classical
  intro r hr
  by_contra hnot
  have hrz := hlow r hnot
  subst r
  have hC := (mem_triangleFamily.mp hT).1
  have hTwo : 1 < (T.erase z).card := by rw [card_erase_of_mem hr,hC.card_eq]; decide
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hTwo
  have hm (u : V) (hu : u ∈ T.erase z) : u=w := by
    have hA := hC.isClique hr (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm
    have hh := mem_cutNbrs.mpr hA
    rwa [hz,mem_singleton] at hh
  exact hab ((hm _ ha).trans (hm _ hb).symm)

theorem outside_highSide_eq_cross_of_single_leaf (G : SimpleGraph V)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w})
    (hlow : ∀ v, v ∉ highVertices G → v=z) (b : Bool)
    {v : V} (hv : v ∈ highSide G c b) :
    cutNbrs G v \ highSide G c b = crossNbrs G c v := by
  classical
  have hvc := (highSide_mem.mp hv).2
  have hzCross : c z ≠ c w := by
    have hs := maximal_cut_stable G c hMax z
    rw [hz,card_singleton] at hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(crossNbrs G c z).card by omega)
    have hh := mem_crossNbrs.mp hx
    have hxw : x=w := by
      have h := mem_cutNbrs.mpr hh.1
      rwa [hz,mem_singleton] at h
    exact hxw ▸ hh.2
  ext x
  rw [mem_sdiff,mem_cutNbrs,highSide_mem,mem_crossNbrs]
  constructor
  · intro ⟨hAdj,hNot⟩
    refine ⟨hAdj,?_⟩
    intro he
    have hxb := he.symm.trans hvc
    have hxN : x ∉ highVertices G := fun hh=>hNot ⟨hh,hxb⟩
    have hxz := hlow x hxN
    subst x
    have hvw : v=w := by
      have h := mem_cutNbrs.mpr hAdj.symm
      rwa [hz,mem_singleton] at h
    exact hzCross (he.symm.trans (congrArg c hvw))
  · intro ⟨ha,hNe⟩
    exact ⟨ha,fun hx => hNe (hvc.trans hx.2.symm)⟩

#print axioms canOmit_insert_of_outside
#print axioms triangle_count_cover_of_single_leaf
#print axioms outside_highSide_eq_cross_of_single_leaf


noncomputable def fragileSide (G : SimpleGraph V) (c : V → Bool) (b : Bool) : Finset V :=
  (highSide G c b).filter (fun v => (crossNbrs G c v).card=2)

noncomputable def fragileExceptions (G : SimpleGraph V) (c : V → Bool) (b : Bool) : Finset V :=
  (fragileSide G c (!b)).biUnion (fun v => crossNbrs G c v ∩ highSide G c b)

theorem fragileExceptions_sub (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    fragileExceptions G c b ⊆ highSide G c b :=
  biUnion_subset.mpr (fun _ _ => inter_subset_right)

theorem fragileExceptions_card (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    (fragileExceptions G c b).card ≤ 2*(fragileSide G c (!b)).card := by
  classical
  calc
    _ ≤ ∑ v ∈ fragileSide G c (!b), (crossNbrs G c v ∩ highSide G c b).card := card_biUnion_le
    _ ≤ ∑ _ ∈ fragileSide G c (!b), 2 := sum_le_sum (fun v hv=> by
      have hh := (mem_filter.mp hv).2
      exact (card_le_card inter_subset_left).trans_eq hh)
    _ = _ := by simp [Nat.mul_comm]

theorem regular_same_neighbors_le_one (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w})
    (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {x : V} (hx : x ∈ highSide G c b) (hxEx : x ∉ fragileExceptions G c b) :
    ((cutNbrs G x) ∩ highSide G c b).card≤1 := by
  classical
  let A := highSide G c (!b)
  let B := highSide G c b
  have hxc := (highSide_mem.mp hx).2
  have hxNot : x ∉ A := by
    intro h
    have he := (highSide_mem.mp h).2.symm.trans hxc
    cases b <;> contradiction
  have hDis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    have he := (highSide_mem.mp hvA).2.symm.trans (highSide_mem.mp hvB).2
    cases b <;> contradiction
  by_contra hn
  have hNew : 2 ≤ ((cutNbrs G x) \ A).card := by
    have hh := card_le_card (s:=cutNbrs G x ∩ B) (t:=cutNbrs G x \ A)
      (fun _ hu => mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
        fun h=>Finset.disjoint_left.mp hDis h (mem_inter.mp hu).2⟩)
    change ¬(cutNbrs G x ∩ B).card≤1 at hn
    omega
  have hO : CanOmit G (insert x A) := by
    apply canOmit_insert_of_outside G A hNew
    intro v hv
    have hEq := outside_highSide_eq_cross_of_single_leaf G c hMax z w hz hlow (!b) hv
    change cutNbrs G v \ A = crossNbrs G c v at hEq
    rw [hEq]
    have hc := maximal_cut_stable G c hMax v
    have hd := mem_highVertices.mp (highSide_mem.mp hv).1
    by_cases hc2 : (crossNbrs G c v).card=2
    · right
      refine ⟨by omega,?_⟩
      intro hxN
      have hxC : x ∈ crossNbrs G c v := mem_crossNbrs.mpr ⟨mem_cutNbrs.mp hxN,
        by
          rw [(highSide_mem.mp hv).2,hxc]
          cases b <;> decide⟩
      apply hxEx
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,hc2⟩,mem_inter.mpr ⟨hxC,hx⟩⟩
    · left; omega
  have hA := highSide_balanced_of_failure G c hMax m hH hT hF (!b)
  have hCard : (insert x A).card=m+1 := by
    rw [card_insert_of_notMem hxNot]
    exact congrArg (·+1) hA
  exact hF ⟨_,hO,by omega⟩

#print axioms fragileExceptions_card
#print axioms regular_same_neighbors_le_one


theorem fragile_count_two_or_three (G : SimpleGraph V) (hShape : CanonicalShape G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {v : V} (hv : v ∈ fragileSide G c b) :
    triangleCount G v=2 ∨ triangleCount G v=3 := by
  classical
  obtain ⟨hV,hCross⟩ := mem_filter.mp hv
  have hHigh := (highSide_mem.mp hV).1
  have hD := mem_highVertices.mp hHigh
  have hStrict := maximal_cut_strict_high G c hMax m hH hT hF v hHigh
  apply nonleaf_supported_degree_three_count_two_or_three G hShape v hHigh (by omega)
  rintro ⟨z,hz⟩
  have h := leaf_support_three_cross_of_failure G c hMax m hH hT hF v z hHigh hz
  omega

theorem highSides_union (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    highSide G c b ∪ highSide G c (!b) = highVertices G := by
  classical
  ext v
  simp only [mem_union,highSide_mem]
  cases b <;> cases c v <;> simp

omit [DecidableEq V] in
theorem highSides_disjoint (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    Disjoint (highSide G c b) (highSide G c (!b)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  have h := (highSide_mem.mp hvA).2.symm.trans (highSide_mem.mp hvB).2
  cases b <;> contradiction

omit [DecidableEq V] in
theorem fragileSides_disjoint (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    Disjoint (fragileSide G c b) (fragileSide G c (!b)) :=
  (highSides_disjoint G c b).mono (filter_subset _ _) (filter_subset _ _)

theorem fragileSides_card_le_two (G : SimpleGraph V) (hShape : CanonicalShape G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (hinj : Function.Injective (triangleCount G)) (b : Bool) :
    (fragileSide G c b).card+(fragileSide G c (!b)).card ≤ 2 := by
  classical
  rw [←card_union_of_disjoint (fragileSides_disjoint G c b),
    ←card_image_of_injOn hinj.injOn]
  have hSub : ((fragileSide G c b) ∪ (fragileSide G c (!b))).image (triangleCount G) ⊆ ({2,3}:Finset ℕ) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    rcases mem_union.mp hv with h | h
    · simpa using fragile_count_two_or_three G hShape c hMax m hH hT hF b h
    · simpa using fragile_count_two_or_three G hShape c hMax m hH hT hF (!b) h
  simpa using card_le_card hSub

noncomputable def linkedRegularNeighbors (G : SimpleGraph V) (c : V → Bool)
    (b : Bool) (x : V) : Finset V :=
  (cutNbrs G x ∩ highSide G c b).filter
    (fun r => r ∉ fragileExceptions G c b ∧ ((cutNbrs G r) ∩ highSide G c b).Nonempty)

theorem pair_budget_seven (r : ℕ) (hr : 7 ≤ r) : 15+r/2 < r.choose 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 7≤r
    · specialize ih h
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change 15+(r+1)/2 < r+r.choose 2
      omega
    · have he : r=6 := by omega
      subst r
      decide

theorem pair_budget_eight (r : ℕ) (hr : 8 ≤ r) : 18+r/2 < r.choose 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 8≤r
    · specialize ih h
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change 18+(r+1)/2 < r+r.choose 2
      omega
    · have he : r=7 := by omega
      subst r
      decide

#print axioms fragile_count_two_or_three
#print axioms fragileSides_card_le_two


theorem highTriangle_split_cover (G : SimpleGraph V) (c : V → Bool)
    (z w : V) (hz : cutNbrs G z={w})
    (hlow : ∀ v, v ∉ highVertices G → v=z)
    (b : Bool) {x : V} (T : Finset V) (hT : T ∈ triangleFamily G x) :
    T.erase x ⊆ highSide G c b ∪ highSide G c (!b) := by
  rw [highSides_union]
  exact (erase_subset _ _).trans (triangle_count_cover_of_single_leaf G z w hz hlow hT)

theorem regular_triangleCount_linked_bound (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {x : V} (hx : x ∈ highSide G c b) (hxReg : x ∉ fragileExceptions G c b)
    (k : ℕ) (hCommon : ∀ a ∈ highSide G c b, G.Adj x a →
      ((cutNbrs G x ∩ cutNbrs G a) ∩ highSide G c (!b)).card ≤ k) :
    triangleCount G x ≤ (linkedRegularNeighbors G c (!b) x).card +
      (fragileExceptions G c (!b)).card.choose 2 + k := by
  classical
  let A := highSide G c b
  let B := highSide G c (!b)
  let S := cutNbrs G x ∩ B
  let K := fragileExceptions G c (!b)
  let R := linkedRegularNeighbors G c (!b) x
  have hReg := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF b hx hxReg
  have hSplit := triangleCount_le_pairs_add_of_common_bound G A B x k
    (highTriangle_split_cover G c z w hz hlow b) hReg hCommon
  have hCharge : (adjacentPairFamily G S).card ≤ R.card + K.card.choose 2 := by
    apply adjacentPairFamily_card_le_charge G S K R
    · intro r hr hReg'
      have hrB := (mem_inter.mp hr).2
      have hD := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF (!b) hrB hReg'
      exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,
        (mem_inter.mp (mem_inter.mp hu).2).2⟩)).trans hD
    · intro r hr hReg' hh
      obtain ⟨u,hu⟩ := hh
      exact mem_filter.mpr ⟨hr,hReg',⟨u,mem_inter.mpr
        ⟨(mem_inter.mp hu).1,(mem_inter.mp (mem_inter.mp hu).2).2⟩⟩⟩
  exact hSplit.trans (Nat.add_le_add_right hCharge _)

theorem regular_cross_three_triangleCount_le_six (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {x : V} (hx : x ∈ highSide G c b) (hxReg : x ∉ fragileExceptions G c b)
    (h3 : (crossNbrs G c x).card=3) :
    triangleCount G x ≤ 6 := by
  classical
  let A := highSide G c b
  let B := highSide G c (!b)
  let S := cutNbrs G x ∩ B
  have hb : S.card ≤ 3 := by
    rw [←h3]
    apply card_le_card
    intro y hy
    obtain ⟨had,hyB⟩ := mem_inter.mp hy
    exact mem_crossNbrs.mpr ⟨mem_cutNbrs.mp had,by
      rw [(highSide_mem.mp hyB).2,(highSide_mem.mp hx).2]
      cases b <;> decide⟩
  have hS : (adjacentPairFamily G S).card ≤ 3 := by
    have ho : (adjacentPairFamily G S).card ≤ S.card.choose 2 := by
      rw [←card_powersetCard]
      exact card_le_card (filter_subset _ _)
    exact ho.trans ((Nat.choose_le_choose 2 hb).trans_eq (by decide))
  have hReg := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF b hx hxReg
  have hSplit := triangleCount_le_pairs_add_of_common_bound G A B x 3
    (highTriangle_split_cover G c z w hz hlow b) hReg
    (fun _ _ _ => (card_le_card (fun _ h=>mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩)).trans hb)
  exact hSplit.trans (Nat.add_le_add_right hS 3)

theorem linked_neighbors_fails_budget (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {x : V} (hx : x ∈ highSide G c b) :
    let R := linkedRegularNeighbors G c (!b) x
    let C := ((highSide G c b).erase x).filter (fun v => (crossNbrs G c v).card=3)
    R.card.choose 2 ≤ C.card*3 + R.card/2 := by
  classical
  dsimp only
  let A := highSide G c b
  let B := highSide G c (!b)
  let R := linkedRegularNeighbors G c (!b) x
  let C := (A.erase x).filter (fun v => (crossNbrs G c v).card=3)
  change R.card.choose 2 ≤ C.card*3 + R.card/2
  have hR {r : V} (hr : r ∈ R) : G.Adj x r ∧ r∈B ∧ r∉fragileExceptions G c (!b) ∧
      ((cutNbrs G r) ∩ B).Nonempty := by
    obtain ⟨hr1,hr2,hr3⟩ := mem_filter.mp hr
    exact ⟨mem_cutNbrs.mp (mem_inter.mp hr1).1,(mem_inter.mp hr1).2,hr2,hr3⟩
  have hcard := highSide_balanced_of_failure G c hMax m hH hT hF b
  have hAB := highSides_disjoint G c b
  have hAR : Disjoint A R := hAB.mono_right (fun _ hr=>(hR hr).2.1)
  by_contra hN
  have hC : (A.erase x).filter (fun v => ((cutNbrs G v) \ A).card=3) = C := by
    ext v
    rw [mem_filter,show v∈C↔_ from mem_filter]
    constructor <;> rintro ⟨hv,hh⟩ <;> refine ⟨hv,?_⟩
    · have he := outside_highSide_eq_cross_of_single_leaf G c hMax z w hz hlow b (mem_of_mem_erase hv)
      exact (congrArg Finset.card he).symm.trans hh
    · have he := outside_highSide_eq_cross_of_single_leaf G c hMax z w hz hlow b (mem_of_mem_erase hv)
      exact (congrArg Finset.card he).trans hh
  have hCond (v : V) (hv : v ∈ A.erase x) :
      3 ≤ ((cutNbrs G v) \ A).card ∨
      (2 ≤ ((cutNbrs G v) \ A).card ∧ Disjoint (cutNbrs G v \ A) R) := by
    have hvA := mem_of_mem_erase hv
    have he := outside_highSide_eq_cross_of_single_leaf G c hMax z w hz hlow b hvA
    change cutNbrs G v \ A = _ at he
    rw [he]
    have hd := mem_highVertices.mp (highSide_mem.mp hvA).1
    have hc := maximal_cut_stable G c hMax v
    by_cases hh : (crossNbrs G c v).card = 2
    · right
      refine ⟨by omega,Finset.disjoint_left.mpr ?_⟩
      intro r hrc hrr
      apply (hR hrr).2.2.1
      refine mem_biUnion.mpr ⟨v,?_,mem_inter.mpr ⟨hrc,(hR hrr).2.1⟩⟩
      have hvF : v ∈ fragileSide G c b := mem_filter.mpr ⟨hvA,hh⟩
      simpa only [Bool.not_not] using hvF
    · left; omega
  have hPair := omit_swap_safe_pair_degree_one G A R x hx hAR (by rw [hC]; omega) hCond
    (fun _ hr=>(hR hr).1.symm)
    (fun r hr => by
      have hrB := (hR hr).2.1
      have hD := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF (!b) hrB (hR hr).2.2.1
      exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,(hR (mem_inter.mp hu).2).2.1⟩)).trans hD)
    (fun r hr=>by
      obtain ⟨p,hp⟩ := (hR hr).2.2.2
      obtain ⟨ha,hb⟩ := mem_inter.mp hp
      exact ⟨p,fun hh=>Finset.disjoint_left.mp hAB hh hb,mem_cutNbrs.mp ha⟩)
  obtain ⟨S,hS,hSc⟩ := hPair
  exact hF ⟨S,hS,by dsimp [A] at hSc; omega⟩

#print axioms regular_triangleCount_linked_bound
#print axioms regular_cross_three_triangleCount_le_six
#print axioms linked_neighbors_fails_budget


theorem regular_triangleCount_opposite_clean_bound (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (b : Bool) {x : V} (hx : x ∈ highSide G c b) (hxReg : x ∉ fragileExceptions G c b)
    (hClean : (fragileExceptions G c (!b)).card=0) :
    triangleCount G x ≤ m/2+m := by
  classical
  let A := highSide G c b
  let B := highSide G c (!b)
  let S := cutNbrs G x ∩ B
  have hB := highSide_balanced_of_failure G c hMax m hH hT hF (!b)
  have hS : S.card≤m := (card_le_card inter_subset_right).trans_eq hB
  have hM : (adjacentPairFamily G S).card ≤ m/2 := by
    apply (adjacent_pairs_card_le_half G S ?_).trans (by omega)
    intro r hr
    have hrB : r ∈ B := (mem_inter.mp hr).2
    have hn : r ∉ fragileExceptions G c (!b) := by simp [card_eq_zero.mp hClean]
    have hD := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF (!b) hrB hn
    exact (card_le_card (fun _ hu=>mem_inter.mpr ⟨(mem_inter.mp hu).1,
      (mem_inter.mp (mem_inter.mp hu).2).2⟩)).trans hD
  have hReg := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF b hx hxReg
  have hSplit := triangleCount_le_pairs_add_of_common_bound G A B x m
    (highTriangle_split_cover G c z w hz hlow b) hReg
    (fun _ _ _ => (card_le_card inter_subset_right).trans_eq hB)
  exact hSplit.trans (Nat.add_le_add_right hM m)

theorem clean_side_mixed_count_lt (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (hinj : Function.Injective (triangleCount G))
    (b : Bool) (hClean : (fragileExceptions G c b).card=0)
    (x a : V) (hx : x ∈ highSide G c b) (ha : a ∈ highSide G c b) (hxa : G.Adj x a) :
    ((cutNbrs G x ∩ cutNbrs G a) ∩ highSide G c (!b)).card ≤ m-1 := by
  classical
  let A := highSide G c b
  let B := highSide G c (!b)
  let D := (cutNbrs G x ∩ cutNbrs G a) ∩ B
  change D.card≤m-1
  have hB := highSide_balanced_of_failure G c hMax m hH hT hF (!b)
  have hA := highSide_balanced_of_failure G c hMax m hH hT hF b
  have hPos : 0<m := (card_pos.mpr ⟨x,hx⟩).trans_eq hA
  have hSub : D ⊆ B := inter_subset_right
  by_contra h
  change B.card=m at hB
  have hBC : B.card≤D.card := by omega
  have hDB := eq_of_subset_of_card_le hSub hBC
  have hTwins : triangleCount G x=triangleCount G a := by
    apply triangleCount_eq_of_twins_on G (highVertices G)
    · intro y hy hyx hya
      rw [←highSides_union G c b] at hy
      rcases mem_union.mp hy with hyA | hyB
      · have hNo (r : V) : r ∉ fragileExceptions G c b := by simp [card_eq_zero.mp hClean]
        have hRx := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF b hx (hNo _)
        have hRa := regular_same_neighbors_le_one G c hMax z w hz hlow m hH hT hF b ha (hNo _)
        have hxN : a ∈ cutNbrs G x ∩ A := mem_inter.mpr ⟨mem_cutNbrs.mpr hxa,ha⟩
        have haN : x ∈ cutNbrs G a ∩ A := mem_inter.mpr ⟨mem_cutNbrs.mpr hxa.symm,hx⟩
        have hyxN : ¬G.Adj x y := fun hh => hya
          (card_le_one.mp hRx y (mem_inter.mpr ⟨mem_cutNbrs.mpr hh,hyA⟩) a hxN)
        have hyaN : ¬G.Adj a y := fun hh => hyx
          (card_le_one.mp hRa y (mem_inter.mpr ⟨mem_cutNbrs.mpr hh,hyA⟩) x haN)
        exact ⟨fun hh=>(hyxN hh).elim,fun hh=>(hyaN hh).elim⟩
      · have hh : y∈D := hDB.symm ▸ hyB
        have hh' := mem_inter.mp (mem_inter.mp hh).1
        exact ⟨fun _=>mem_cutNbrs.mp hh'.2,fun _=>mem_cutNbrs.mp hh'.1⟩
    · intro v _ T hTT
      exact triangle_count_cover_of_single_leaf G z w hz hlow hTT
  exact hxa.ne (hinj hTwins)

theorem cross_three_blockers_card (G : SimpleGraph V) (hShape : CanonicalShape G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (z w : V) (hz : cutNbrs G z={w}) (hlow : ∀ v, v ∉ highVertices G → v=z)
    (m : ℕ) (hH : (highVertices G).card=2*m)
    (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (hinj : Function.Injective (triangleCount G))
    (b : Bool) (x : V) :
    (((highSide G c b).erase x).filter (fun v => (crossNbrs G c v).card=3)).card +
      (fragileSide G c b).card + (fragileSide G c (!b)).card ≤ 6 + (fragileExceptions G c b).card := by
  classical
  let C := ((highSide G c b).erase x).filter (fun v => (crossNbrs G c v).card=3)
  let K := fragileExceptions G c b
  let D := C \ K
  let Q := fragileSide G c b ∪ fragileSide G c (!b)
  have hQ : Q.card = (fragileSide G c b).card+(fragileSide G c (!b)).card :=
    card_union_of_disjoint (fragileSides_disjoint G c b)
  have hC : C.card≤D.card+K.card := by
    have ho := card_le_card (s:=C) (t:=D∪K) (fun u hu=> by
      by_cases hk : u∈K
      · exact mem_union_right _ hk
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hk⟩))
    exact ho.trans (card_union_le _ _)
  have hDis : Disjoint D Q := by
    apply Finset.disjoint_left.mpr
    intro u hu huQ
    have h3 := (mem_filter.mp (mem_sdiff.mp hu).1).2
    have h2 : (crossNbrs G c u).card=2 :=
      (mem_union.mp huQ).elim (fun hh=>(mem_filter.mp hh).2) (fun hh=>(mem_filter.mp hh).2)
    omega
  have hPos (v : V) (hv : v ∈ D∪Q) : 1 ≤ triangleCount G v := by
    have hh : v ∈ highVertices G := by
      rcases mem_union.mp hv with hvD | hvQ
      · exact (highSide_mem.mp (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hvD).1).1)).1
      · exact (mem_union.mp hvQ).elim (fun h=>(highSide_mem.mp (mem_filter.mp h).1).1)
          (fun h=>(highSide_mem.mp (mem_filter.mp h).1).1)
    exact high_pos_of_canonical G hShape hh
  have hSix (v : V) (hv : v ∈ D∪Q) : triangleCount G v≤6 := by
    rcases mem_union.mp hv with hvD | hvQ
    · have ⟨hc,hk⟩ := mem_sdiff.mp hvD
      obtain ⟨hv',h3⟩ := mem_filter.mp hc
      exact regular_cross_three_triangleCount_le_six G c hMax z w hz hlow m hH hT hF b
        (mem_of_mem_erase hv') hk h3
    · rcases mem_union.mp hvQ with hvA | hvB
      · have hh := fragile_count_two_or_three G hShape c hMax m hH hT hF b hvA; omega
      · have hh := fragile_count_two_or_three G hShape c hMax m hH hT hF (!b) hvB; omega
  have hh := card_le_interval_plus_exceptions (D∪Q) ∅ (triangleCount G) 1 6
    hinj.injOn hPos (fun v hv _=>hSix v hv)
  rw [card_union_of_disjoint hDis,hQ,card_empty] at hh
  change C.card + _ + _ ≤ 6 + K.card
  omega

#print axioms regular_triangleCount_opposite_clean_bound
#print axioms clean_side_mixed_count_lt
#print axioms cross_three_blockers_card


/-- Exclude the canonical n=t=2m+1, h=2m, one-leaf case for m≥16. -/
theorem no_failure_even_rich_single_leaf (G : SimpleGraph V) (hShape : CanonicalShape G)
    (m : ℕ) (hm : 16 ≤ m) (hN : Fintype.card V=2*m+1)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1)
    (z w : V) (hz : cutNbrs G z={w}) : ¬ Fails G := by
  classical
  intro hF
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image (univ : Finset (V → Bool)) (cutScore G)
    ⟨fun _=>false,mem_univ _⟩
  have hMax (d : V → Bool) : cutScore G d≤cutScore G c := hc d (mem_univ d)
  have hzLow : z ∉ highVertices G := by rw [mem_highVertices,hz,card_singleton]; decide
  have hlow : ∀ v, v ∉ highVertices G → v=z := by
    have he : insert z (highVertices G) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,card_insert_of_notMem hzLow,hN,hH]
    intro v hv
    have hh : v ∈ insert z (highVertices G) := he.symm ▸ mem_univ _
    exact (mem_insert.mp hh).resolve_right hv
  have hinj : Function.Injective (triangleCount G) := by
    have hi : (Finset.univ.image (triangleCount G)).card=(Finset.univ : Finset V).card := by
      rw [card_univ,←countSet,hT,hN]
    intro a b ha
    exact (card_image_iff.mp hi) (mem_univ _) (mem_univ _) ha
  let f := fun b => (fragileSide G c b).card
  let e := fun b => (fragileExceptions G c b).card
  have hF2 (b : Bool) : f b + f (!b) ≤ 2 := fragileSides_card_le_two G hShape c hMax m hH hT hF hinj b
  have hE (b : Bool) : e b≤2*f (!b) := fragileExceptions_card G c b
  have hSide (b : Bool) : (highSide G c b).card=m := highSide_balanced_of_failure G c hMax m hH hT hF b
  let E := fragileExceptions G c false ∪ fragileExceptions G c true
  have hEC : E.card≤4 := by
    have he0 := hE false
    have he1 := hE true
    have hf := hF2 false
    have he := card_union_le (fragileExceptions G c false) (fragileExceptions G c true)
    change E.card≤ e false+e true at he
    simp only [Bool.not_false,Bool.not_true] at he0 he1 hf
    omega
  have hR (b : Bool) (x : V) (hx : x ∈ highSide G c b) :
      let s := (((highSide G c b).erase x).filter (fun v => (crossNbrs G c v).card=3)).card
      (linkedRegularNeighbors G c (!b) x).card.choose 2 ≤ s*3 + (linkedRegularNeighbors G c (!b) x).card/2 ∧
      s + f b + f (!b) ≤ 6 + e b := by
    exact ⟨linked_neighbors_fails_budget G c hMax z w hz hlow m hH hT hF b hx,
      cross_three_blockers_card G hShape c hMax z w hz hlow m hH hT hF hinj b x⟩
  have hReg_not_E (v : V) (hv : v ∉ E) (b : Bool) : v ∉ fragileExceptions G c b := by
    intro h
    apply hv
    cases b
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hBound (v : V) (hv : v ∈ highVertices G) (hvE : v ∉ E) : triangleCount G v≤2*m-5 := by
    by_cases hEq : f false=f true
    · have hEq' (b : Bool) : f b=f (!b) := by cases b <;> simp [hEq]
      let b := c v
      have hvb : v ∈ highSide G c b := highSide_mem.mpr ⟨hv,rfl⟩
      have hf := hF2 b
      have he := hE b
      have he' := hE (!b)
      simp only [Bool.not_not] at he'
      have hOpp : e (!b)≤2 := by have hh := hEq' b; omega
      obtain ⟨hBudget,hS⟩ := hR b v hvb
      have hR7 : (linkedRegularNeighbors G c (!b) v).card≤7 := by
        by_contra hr
        have hB := pair_budget_eight _ (show 8 ≤ (linkedRegularNeighbors G c (!b) v).card by omega)
        have hh := hEq' b
        omega
      have hK : (e (!b)).choose 2 ≤ 1 := (Nat.choose_le_choose 2 hOpp).trans_eq (by decide)
      have ht := regular_triangleCount_linked_bound G c hMax z w hz hlow m hH hT hF b hvb
        (hReg_not_E v hvE b) m (fun _ _ _ => (card_le_card inter_subset_right).trans_eq (hSide (!b)))
      change triangleCount G v ≤ _ + (e (!b)).choose 2 + m at ht
      omega
    · have hChoose : ∃ b : Bool, 0 < f b ∧ f (!b)=0 := by
        have hh := hF2 false
        simp only [Bool.not_false] at hh
        by_cases h0 : f false=0
        · exact ⟨true,by omega,h0⟩
        · exact ⟨false,by omega,by change f true=0; omega⟩
      obtain ⟨b,hPos,hZero⟩ := hChoose
      have hClean : e b=0 := by have hh := hE b; omega
      have hExc : e (!b)≤4 := by
        have hb := hE (!b)
        have hf := hF2 b
        simp only [Bool.not_not] at hb
        omega
      have hvSides : v ∈ highSide G c b ∪ highSide G c (!b) := by rw [highSides_union]; exact hv
      rcases mem_union.mp hvSides with hvA | hvB
      · obtain ⟨hBudget,hS⟩ := hR b v hvA
        have hR6 : (linkedRegularNeighbors G c (!b) v).card≤6 := by
          by_contra hr
          have hB := pair_budget_seven _ (show 7 ≤ (linkedRegularNeighbors G c (!b) v).card by omega)
          omega
        have hK : (e (!b)).choose 2≤6 := (Nat.choose_le_choose 2 hExc).trans_eq (by decide)
        have ht := regular_triangleCount_linked_bound G c hMax z w hz hlow m hH hT hF b hvA
          (hReg_not_E v hvE b) (m-1)
          (fun a ha hxa=>clean_side_mixed_count_lt G c hMax z w hz hlow m hH hT hF hinj b hClean v a hvA ha hxa)
        change triangleCount G v ≤ _ + (e (!b)).choose 2 + (m-1) at ht
        omega
      · have hClean' : (fragileExceptions G c (!(!b))).card=0 := by simpa only [Bool.not_not] using hClean
        have ht := regular_triangleCount_opposite_clean_bound G c hMax z w hz hlow m hH hT hF (!b) hvB
          (hReg_not_E v hvE (!b)) hClean'
        omega
  have hh := card_le_interval_plus_exceptions (highVertices G) E (triangleCount G) 1 (2*m-5)
    hinj.injOn (fun _ hv => high_pos_of_canonical G hShape hv) hBound
  omega

#print axioms no_failure_even_rich_single_leaf


theorem exists_catalog_counterexample_le_32_or_narrow_order33 (G : SimpleGraph V)
    (hc : G.Connected) (hn : 2<Fintype.card V) (hfail : catalogUpperBound G<gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2<@Fintype.card X fX ∧ @Fintype.card X fX≤Fintype.card V ∧ J.Connected ∧
      @catalogUpperBound X fX dX J<gammaTwo J ∧
      (@Fintype.card X fX≤32 ∨
        @Fintype.card X fX=33 ∧ @CanonicalShape X fX dX J ∧
        (let t := (@countSet X fX dX J).card
         let h := (@highVertices X fX J).card
         ((t=31 ∧ (h=29 ∨ h=30)) ∨ (t=33 ∧ h=31)) ∧ 0∈@countSet X fX dX J ∧
           (∃ r : @AlwaysRanked X fX dX J, baselineResidual33 t h r.mask) ∧
           (h=t-1 → ∃ v∈@highVertices X fX J,(@cutNbrs X fX J v).card=3 ∧ ¬∃ z : X,@cutNbrs X fX J z={v}))) := by
  classical
  obtain ⟨X,fX,dX,J,hX,hXV,hJC,hJF,hResidual⟩ :=
    exists_catalog_counterexample_le_32_or_rich_order33 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,hXV,hJC,hJF,?_⟩
  rcases hResidual with h32 | ⟨h33,hShape,ht,hh,hZero,hMask,hDeg⟩
  · exact Or.inl h32
  · refine Or.inr ⟨h33,hShape,?_,hZero,hMask,hDeg⟩
    let _ : Fintype X := fX
    let _ : DecidableEq X := dX
    change ((countSet J).card=31 ∧ ((highVertices J).card=29 ∨ (highVertices J).card=30)) ∨
      ((countSet J).card=33 ∧ (highVertices J).card=31)
    change (countSet J).card=31 ∨ (countSet J).card=33 at ht
    change (highVertices J).card=(countSet J).card-2 ∨
      (highVertices J).card=(countSet J).card-1 at hh
    rcases ht with ht | ht
    · exact Or.inl ⟨ht,by rcases hh <;> omega⟩
    · have h31 : (highVertices J).card=31 ∨ (highVertices J).card=32 := by rcases hh <;> omega
      rcases h31 with h31 | h32
      · exact Or.inr ⟨ht,h31⟩
      · exfalso
        change 0 ∈ countSet J at hZero
        have hShape' := hShape
        rcases hShape' with ⟨_,hPos⟩ | ⟨z,w,_,_,_,_,_,hZN⟩
        · obtain ⟨v,_,hh⟩ := mem_image.mp hZero
          have h := hPos v
          omega
        · have hNbr : cutNbrs J z={w} := by
            ext u
            rw [mem_cutNbrs,mem_singleton,hZN]
          exact no_failure_even_rich_single_leaf J hShape 16 (by decide) h33 h32 ht z w hNbr
            ((@fails_iff_gammaTwo_gt X fX dX J).mpr hJF)

#print axioms exists_catalog_counterexample_le_32_or_narrow_order33

end Wowii384b.Kernel
