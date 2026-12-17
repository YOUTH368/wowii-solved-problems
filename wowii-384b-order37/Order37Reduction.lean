import AlwaysCap38Close
import Order39Close

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 18000 in
theorem caps39_case16 (G : SimpleGraph V) (x : V) (m : Caps39) (c : Fin 6 ↪ V)
    (e : Fin 39 ≃ (highVertices G : Set V)) (hP : (highVertices G).card = 39)
    (hxP : x ∉ highVertices G) (hNx2 : (cutNbrs G x).card = 2)
    (hAct : ∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card)
    (hCenter : ∀ j, m j = false →
      (cutNbrs G (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧
        cutNbrs G (c j) ⊆ highVertices G)
    (hCP : (caps39Alive m).map c ⊆ highVertices G)
    (hUP : (insert x ((caps39Alive m).map c)).biUnion (cutNbrs G) ⊆
      highVertices G \ insert x ((caps39Alive m).map c))
    (hEnough : ¬ caps39Need m ≤ ((insert x ((caps39Alive m).map c)).biUnion (cutNbrs G)).card)
    (h16 : caps39Code m = 16) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  let I := caps39Alive m
  let C := I.map c
  let CC := insert x C
  let U := CC.biUnion N
  let L := N x
  have hPC : P.card = 39 := hP
  have hm (j : Fin 6) (hj : j ∈ I) : m j = false := (mem_filter.mp hj).2
  have hCU {j : Fin 6} (hj : j ∈ I) : N (c j) ⊆ U := by
    intro v hv
    exact mem_biUnion.mpr ⟨c j,mem_insert_of_mem (mem_map.mpr ⟨j,hj,rfl⟩),hv⟩
  have hLU : L ⊆ U := fun v hv => mem_biUnion.mpr ⟨x,mem_insert_self _ _,hv⟩
  have hLP {v : V} (hv : v ∈ L) : x ∈ N v ∧ capPromise N P C v x :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 hv).symm,Or.inl hxP⟩
  have hCPR {j : Fin 6} {v : V} (hj : j ∈ I) (hv : v ∈ N (c j)) :
      c j ∈ N v ∧ capPromise N P C v (c j) :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 hv).symm,Or.inr
      ⟨mem_map.mpr ⟨j,hj,rfl⟩,cutNbrs_sub_insert_of_simplicial G (c j) v (hCenter j (hm j hj)).2.1 hv⟩⟩
  have hProm v (hv : v ∈ U) : v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a := by
    refine ⟨fun h => (mem_sdiff.mp (hUP hv)).2 (mem_insert_of_mem h),?_⟩
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp hu with huX | hu
    · have he' : v ∈ L := by simpa only [huX,L] using he
      exact ⟨x,(hLP he').1,(hLP he').2⟩
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
      exact ⟨c j,(hCPR hj he).1,(hCPR hj he).2⟩
  change ¬ caps39Need m ≤ U.card at hEnough
  have hM := caps39_pattern_shapes m
  have h8 := hM.2.1 h16
  have hneed : caps39Need m = 9 := by simp [caps39Need,h16]
  have h8sz : (N (c 5)).card = 8 := (hCenter 5 (hm 5 h8)).1
  have hU8 : U.card ≤ (N (c 5)).card := by rw [h8sz]; omega
  have hUS : N (c 5) = U := eq_of_subset_of_card_le (hCU h8) hU8
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < L.card by
    change 0 < (N x).card
    rw [hNx2]
    decide)
  have hwU := hLU hw
  have hDC : ({w} : Finset V) ⊆ U := singleton_subset_iff.mpr hwU
  apply caps39_sponsor_omission G P hPC x hxP hNx2 e m C U {w} hDC
    (hUP.trans sdiff_subset) hAct hProm
  · intro v hv
    have he : v = w := mem_singleton.mp hv
    subst v
    have hp := hLP hw
    have hc' := hCPR h8 (hUS.symm ▸ hwU)
    exact ⟨x,c 5,hp.1,hc'.1,fun h => hxP (h.symm ▸ (hCP (mem_map.mpr ⟨5,h8,rfl⟩))),
      hp.2,hc'.2⟩
  · rw [← hUS,h8sz,card_singleton,Nat.one_mul]
    exact (caps39SubsetCertificate m).2.1 h16

set_option maxHeartbeats 18000 in
theorem caps39_case56 (G : SimpleGraph V) (x : V) (m : Caps39) (c : Fin 6 ↪ V)
    (e : Fin 39 ≃ (highVertices G : Set V)) (hP : (highVertices G).card = 39)
    (hxP : x ∉ highVertices G) (hNx2 : (cutNbrs G x).card = 2)
    (hAct : ∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card)
    (hCenter : ∀ j, m j = false →
      (cutNbrs G (c j)).card = j.val+3 ∧ G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧
        cutNbrs G (c j) ⊆ highVertices G)
    (hCP : (caps39Alive m).map c ⊆ highVertices G)
    (hUP : (insert x ((caps39Alive m).map c)).biUnion (cutNbrs G) ⊆
      highVertices G \ insert x ((caps39Alive m).map c))
    (hEnough : ¬ caps39Need m ≤ ((insert x ((caps39Alive m).map c)).biUnion (cutNbrs G)).card)
    (hUall : ∀ w ∈ insert x ((caps39Alive m).map c),
      cutNbrs G w ⊆ highVertices G \ insert x ((caps39Alive m).map c))
    (hcl : ∀ w ∈ insert x ((caps39Alive m).map c), G.IsClique (↑(cutNbrs G w) : Set V))
    (h56 : caps39Code m = 56) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  let I := caps39Alive m
  let C := I.map c
  let CC := insert x C
  let U := CC.biUnion N
  let L := N x
  have hPC : P.card = 39 := hP
  have hm (j : Fin 6) (hj : j ∈ I) : m j = false := (mem_filter.mp hj).2
  have hCU {j : Fin 6} (hj : j ∈ I) : N (c j) ⊆ U := by
    intro v hv
    exact mem_biUnion.mpr ⟨c j,mem_insert_of_mem (mem_map.mpr ⟨j,hj,rfl⟩),hv⟩
  have hLU : L ⊆ U := fun v hv => mem_biUnion.mpr ⟨x,mem_insert_self _ _,hv⟩
  have hLP {v : V} (hv : v ∈ L) : x ∈ N v ∧ capPromise N P C v x :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 hv).symm,Or.inl hxP⟩
  have hCPR {j : Fin 6} {v : V} (hj : j ∈ I) (hv : v ∈ N (c j)) :
      c j ∈ N v ∧ capPromise N P C v (c j) :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 hv).symm,Or.inr
      ⟨mem_map.mpr ⟨j,hj,rfl⟩,cutNbrs_sub_insert_of_simplicial G (c j) v (hCenter j (hm j hj)).2.1 hv⟩⟩
  have hProm v (hv : v ∈ U) : v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a := by
    refine ⟨fun h => (mem_sdiff.mp (hUP hv)).2 (mem_insert_of_mem h),?_⟩
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp hu with huX | hu
    · have he' : v ∈ L := by simpa only [huX,L] using he
      exact ⟨x,(hLP he').1,(hLP he').2⟩
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
      exact ⟨c j,(hCPR hj he).1,(hCPR hj he).2⟩
  change ¬ caps39Need m ≤ U.card at hEnough
  have hM := caps39_pattern_shapes m
  obtain ⟨hIc,h0,h1,h2,hAll⟩ := hM.2.2.2.2 h56
  have hneed : caps39Need m = 6 := by simp [caps39Need,h56]
  let A := N (c 0)
  let B := N (c 1)
  let D := N (c 2)
  have hA : A.card = 3 := (hCenter 0 (hm 0 h0)).1
  have hB : B.card = 4 := (hCenter 1 (hm 1 h1)).1
  have hD : D.card = 5 := (hCenter 2 (hm 2 h2)).1
  have hUD : U.card ≤ D.card := by rw [hD]; omega
  have hDU : D = U := eq_of_subset_of_card_le (hCU h2) hUD
  have hUc : U.card = 5 := hDU ▸ hD
  rcases five_support_reserve U A B L hUc hA hB hNx2 (hCU h0) (hCU h1) hLU with
    hW | ⟨R,hRB,hLR,hR3,hRA⟩
  · apply caps39_saturation_omission G P hPC x hxP hNx2 e m C U hUc (hUP.trans sdiff_subset) hAct _ h56
    intro v hv
    have hvD : v ∈ D := hDU.symm ▸ hv
    have hz := hCPR h2 hvD
    have hp : v ∈ A∪B∪L := hW.symm ▸ hv
    refine ⟨(hProm v hv).1,?_⟩
    rcases mem_union.mp hp with hh | hh
    · rcases mem_union.mp hh with hh | hh
      · have hh' := hCPR h0 hh
        exact ⟨c 2,c 0,hz.1,hh'.1,fun h => (by decide : (2 : Fin 6) ≠ 0) (c.injective h),hz.2,hh'.2⟩
      · have hh' := hCPR h1 hh
        exact ⟨c 2,c 1,hz.1,hh'.1,fun h => (by decide : (2 : Fin 6) ≠ 1) (c.injective h),hz.2,hh'.2⟩
    · have hh' := hLP hh
      have hc2 : c 2 ∈ P := hCP (mem_map.mpr ⟨2,h2,rfl⟩)
      exact ⟨c 2,x,hz.1,hh'.1,fun h => hxP (h ▸ hc2),hz.2,hh'.2⟩
  · have hRU : R ⊆ U := hRB.trans (hCU h1)
    have hR2 : 2 ≤ R.card := hNx2.ge.trans (card_le_card hLR)
    have hHit (w : V) (hw : w ∈ CC) : 2 ≤ (R∩N w).card := by
      rcases mem_insert.mp hw with rfl | hh
      · rw [inter_eq_right.mpr hLR]
        exact hNx2.ge
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
        rcases hAll j hj with rfl | rfl | rfl
        · exact hRA
        · rw [inter_eq_left.mpr hRB]
          exact hR2
        · have hRD : R ⊆ D := hDU.symm ▸ hRU
          rw [inter_eq_left.mpr hRD]
          exact hR2
    have hC3 : C.card = 3 := by
      change (I.map c).card = 3
      rw [card_map]
      exact hIc
    exact caps39_apply_reserve G C R x hP hxP hCP (by omega) hRU hUall hcl hHit


structure Order41Anchor (G : SimpleGraph V) where
  x : V
  e : Fin 39 ≃ (highVertices G : Set V)
  mask : Caps39
  centers : Fin 6 ↪ V
  highCard : (highVertices G).card = 39
  lowOutside : x ∉ highVertices G
  lowDegree : (cutNbrs G x).card = 2
  estimate : ∀ i : Fin 39, caps39Degree mask i.val ≤ (cutNbrs G (e i).val).card
  capData : ∀ j, mask j = false →
      (cutNbrs G (centers j)).card = j.val+3 ∧
      G.IsClique (↑(insert (centers j) (cutNbrs G (centers j))) : Set V) ∧
      cutNbrs G (centers j) ⊆ highVertices G
  capHigh : (caps39Alive mask).map centers ⊆ highVertices G
  supportSubset : (insert x ((caps39Alive mask).map centers)).biUnion (cutNbrs G) ⊆
      highVertices G \ insert x ((caps39Alive mask).map centers)
  allNeighbors : ∀ w ∈ insert x ((caps39Alive mask).map centers),
      cutNbrs G w ⊆ highVertices G \ insert x ((caps39Alive mask).map centers)
  allClique : ∀ w ∈ insert x ((caps39Alive mask).map centers), G.IsClique (↑(cutNbrs G w) : Set V)
  promise : ∀ w ∈ (insert x ((caps39Alive mask).map centers)).biUnion (cutNbrs G),
      w ∉ (caps39Alive mask).map centers ∧ ∃ a ∈ cutNbrs G w,
        capPromise (cutNbrs G) (highVertices G) ((caps39Alive mask).map centers) w a

set_option maxHeartbeats 20000 in
theorem order41_anchor_data (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V = 41) (ht : (countSet G).card = 41)
    (hInj : Function.Injective (triangleCount G)) (hP : (highVertices G).card = 39) :
    Nonempty (Order41Anchor G) := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  obtain ⟨_z,x,_l,a,b,_,hab,_,hxP,_,ha,hb,_,_,hNx,hMin⟩ :=
    canonical_two_low_structure G hshape (by omega) hInj
  change N x = {a,b} at hNx
  have hNx2 : (N x).card = 2 := by rw [hNx]; simp [hab]
  have hNxP : N x ⊆ P := by
    intro y hy
    rcases mem_insert.mp (hNx ▸ hy) with rfl | hz
    · exact ha
    · exact (mem_singleton.mp hz).symm ▸ hb
  have hxpos : 0 < triangleCount G x := by
    rcases hshape with ⟨_,hp⟩ | ⟨z',w,hz',_,_,_,huniq,hZ⟩
    · exact hp _
    · by_contra h
      have he : x = z' := huniq x (by omega)
      have hZ1 : (N z').card = 1 := by
        have e : N z' = {w} := by ext v; rw [mem_cutNbrs,mem_singleton,hZ]
        simp [e]
      rw [he,hZ1] at hNx2
      omega
  have hNxClique : G.IsClique (↑(insert x (N x)) : Set V) := by
    apply closed_clique_of_triangle_cap G x
    have h0 := positive_nonhigh_count_one G x hxpos hxP
    rw [hNx2,h0]
    decide
  obtain ⟨e,m,c,hcE,hAct,hCenter,hIndependent⟩ := exists_order41_ranked_cap_family G hInj ht hP hMin
  let I := caps39Alive m
  let C := I.map c
  let CC := insert x C
  let U := CC.biUnion N
  let L := N x
  have hm (j : Fin 6) (hj : j ∈ I) : m j = false := (mem_filter.mp hj).2
  have hCP : C ⊆ P := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    rw [hcE]
    exact (e _).prop
  have hxC : x ∉ C := fun h => hxP (hCP h)
  have hCU {j : Fin 6} (hj : j ∈ I) : N (c j) ⊆ U := by
    intro v hv
    exact mem_biUnion.mpr ⟨c j,mem_insert_of_mem (mem_map.mpr ⟨j,hj,rfl⟩),hv⟩
  have hLU : L ⊆ U := fun v hv => mem_biUnion.mpr ⟨x,mem_insert_self _ _,hv⟩
  have hUall : ∀ w ∈ CC, N w ⊆ P \ CC := by
    intro w hw u hu
    rcases mem_insert.mp hw with rfl | h
    · refine mem_sdiff.mpr ⟨hNxP hu,?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hh
      · exact G.irrefl (mem_cutNbrs.1 hu)
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
        exact hxP ((hCenter j (hm j hj)).2.2 (mem_cutNbrs.mpr (mem_cutNbrs.1 hu).symm))
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      refine mem_sdiff.mpr ⟨(hCenter j (hm j hj)).2.2 hu,?_⟩
      intro hh
      rcases mem_insert.mp hh with rfl | hh
      · exact hxP ((hCenter j (hm j hj)).2.2 hu)
      · obtain ⟨k,hk,rfl⟩ := mem_map.mp hh
        exact hIndependent j k (hm j hj) (hm k hk) (mem_cutNbrs.1 hu)
  have hUP : U ⊆ P \ CC := by
    intro v hv
    obtain ⟨w,hw,hv⟩ := mem_biUnion.mp hv
    exact hUall w hw hv
  have hcl : ∀ w ∈ CC, G.IsClique (↑(N w) : Set V) := by
    intro w hw a ha b hb hab
    rcases mem_insert.mp hw with rfl | hw
    · exact hNxClique (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      exact (hCenter j (hm j hj)).2.1 (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
  have hLP {v : V} (h : v ∈ L) : x ∈ N v ∧ capPromise N P C v x :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 h).symm,Or.inl hxP⟩
  have hCPR {j : Fin 6} {v : V} (hj : j ∈ I) (hv : v ∈ N (c j)) :
      c j ∈ N v ∧ capPromise N P C v (c j) :=
    ⟨mem_cutNbrs.2 (mem_cutNbrs.1 hv).symm,Or.inr
      ⟨mem_map.mpr ⟨j,hj,rfl⟩,cutNbrs_sub_insert_of_simplicial G (c j) v (hCenter j (hm j hj)).2.1 hv⟩⟩
  have hProm v (hv : v ∈ U) : v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a := by
    refine ⟨fun h => (mem_sdiff.mp (hUP hv)).2 (mem_insert_of_mem h),?_⟩
    obtain ⟨u,hu,he⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp hu with huX | hu
    · have he' : v ∈ L := by simpa only [huX,L] using he
      exact ⟨x,(hLP he').1,(hLP he').2⟩
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
      exact ⟨c j,(hCPR hj he).1,(hCPR hj he).2⟩
  exact ⟨⟨x,e,m,c,hP,hxP,hNx2,hAct,hCenter,hCP,hUP,hUall,hcl,hProm⟩⟩

#print axioms order41_anchor_data


set_option maxHeartbeats 15000 in
theorem caps39_large_support (G : SimpleGraph V)
    (P : Finset V) (hP : P.card = 39) (x : V) (hxP : x ∉ P)
    (hx2 : (cutNbrs G x).card = 2) (e : Fin 39 ≃ (P : Set V)) (m : Caps39)
    (C S : Finset V) (hSP : S ⊆ P)
    (hAct : ∀ i : Fin 39, caps39Degree m i.val ≤ (cutNbrs G (e i).val).card)
    (hS : ∀ v ∈ S, v ∉ C ∧ ∃ a ∈ cutNbrs G v, capPromise (cutNbrs G) P C v a)
    (hb : caps39Need m ≤ S.card) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  have hdd : ∀ v ∈ (∅ : Finset V), ∃ a b, a ∈ cutNbrs G v ∧ b ∈ cutNbrs G v ∧ a ≠ b ∧
      capPromise (cutNbrs G) P C v a ∧ capPromise (cutNbrs G) P C v b := by
    intro v hv
    exact (notMem_empty v hv).elim
  have hscore : (39 : ℕ).choose 25 * 20 <
      caps39Base m + caps39Gain (caps39Need m) := (caps39SubsetCertificate m).1
  have hmore : caps39Base m + caps39Gain (caps39Need m) ≤ caps39Base m + caps39Gain S.card :=
    Nat.add_le_add_left (caps39Gain_mono hb) (caps39Base m)
  have hlast : caps39Base m + caps39Gain S.card ≤
      caps39Base m + caps39Gain S.card + (∅ : Finset V).card*(caps39U-oneFixedNumerator 39 10 25) :=
    Nat.le_add_right _ _
  have hsc := hscore.trans_le (hmore.trans hlast)
  exact caps39_sponsor_omission G P hP x hxP hx2 e m C S ∅ (empty_subset _) hSP hAct hS hdd hsc

#print axioms caps39_large_support


theorem caps39_eliminate_small_union (G : SimpleGraph V) (dat : Order41Anchor G)
    (hEnough : ¬ caps39Need dat.mask ≤
      ((insert dat.x ((caps39Alive dat.mask).map dat.centers)).biUnion (cutNbrs G)).card)
    (hq : 4 ≤ (caps39Alive dat.mask).card)
    (h0 : 0 ∈ caps39Alive dat.mask) (h1 : 1 ∈ caps39Alive dat.mask)
    (hNeed : caps39Need dat.mask = (caps39Alive dat.mask).card+4) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  have hxC : dat.x ∉ (caps39Alive dat.mask).map dat.centers :=
    fun h => dat.lowOutside (dat.capHigh h)
  rcases caps39_reserve_or_large G dat.centers (caps39Alive dat.mask) dat.x hxC dat.highCard
    dat.lowDegree h0 h1 hq (fun j hj => (dat.capData j (mem_filter.mp hj).2).1)
    dat.allNeighbors dat.allClique with h | h
  · exact (hEnough (hNeed.symm ▸ h)).elim
  · exact h

set_option maxHeartbeats 20000 in
theorem Order41Anchor.finish (G : SimpleGraph V) (dat : Order41Anchor G) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  classical
  obtain ⟨x,e,m,c,hP,hxP,hNx2,hAct,hCenter,hCP,hUP,hUall,hcl,hProm⟩ := dat
  let P := highVertices G
  let N := cutNbrs G
  let I := caps39Alive m
  let C := I.map c
  let CC := insert x C
  let U := CC.biUnion N
  have hm (j : Fin 6) (hj : j ∈ I) : m j = false := (mem_filter.mp hj).2
  have hCU {j : Fin 6} (hj : j ∈ I) : N (c j) ⊆ U := by
    intro v hv
    exact mem_biUnion.mpr ⟨c j,mem_insert_of_mem (mem_map.mpr ⟨j,hj,rfl⟩),hv⟩
  have hxC : x ∉ C := fun h => hxP (hCP h)
  have hPC : P.card = 39 := hP
  have hSome (hb : caps39Need m ≤ U.card) : ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card :=
    caps39_large_support G P hPC x hxP hNx2 e m C U (hUP.trans sdiff_subset) hAct hProm hb
  have hCut (q : ℕ) (hq : I.card=q) (hq4 : 4 ≤ q) (h0 : 0∈I) (h1 : 1∈I)
      (hNeed : caps39Need m = q+4)
      (hEnough : ¬ caps39Need m ≤ U.card) : ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
    let d : Order41Anchor G := ⟨x,e,m,c,hP,hxP,hNx2,hAct,hCenter,hCP,hUP,hUall,hcl,hProm⟩
    exact caps39_eliminate_small_union G d hEnough (by change 4 ≤ I.card; omega) h0 h1
      (by change caps39Need m=I.card+4; rw [hq,hNeed])
  have hM := caps39_pattern_shapes m
  by_cases hEnough : caps39Need m ≤ U.card
  · exact hSome hEnough
  rcases caps39_cut_patterns m with h0 | h16 | h32 | h48 | h56 | hDef
  · obtain ⟨hi,hj,hk⟩ := hM.1 h0
    exact hCut 6 hi (by decide) hj hk (by simp [caps39Need,h0]) hEnough
  · exact caps39_case16 G x m c e hP hxP hNx2 hAct hCenter hCP hUP hEnough h16
  · obtain ⟨hi,hj,hk⟩ := hM.2.2.1 h32
    exact hCut 5 hi (by decide) hj hk (by simp [caps39Need,h32]) hEnough
  · obtain ⟨hi,hj,hk⟩ := hM.2.2.2.1 h48
    exact hCut 4 hi (by decide) hj hk (by simp [caps39Need,h48]) hEnough
  · exact caps39_case56 G x m c e hP hxP hNx2 hAct hCenter hCP hUP hEnough hUall hcl h56
  · exfalso
    apply hEnough
    rw [hDef]
    rcases caps39_largest_center m with h | ⟨j,hj,hjEq⟩
    · omega
    · rw [hjEq,← (hCenter j (hm j hj)).1]
      exact card_le_card (hCU hj)

#print axioms Order41Anchor.finish

theorem order41_high39_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V = 41) (ht : (countSet G).card = 41)
    (hInj : Function.Injective (triangleCount G)) (hP : (highVertices G).card = 39) :
    ∃ T : Finset V, CanOmit G T ∧ 21 ≤ T.card := by
  obtain ⟨data⟩ := order41_anchor_data G hshape hn ht hInj hP
  exact Order41Anchor.finish G data

#print axioms order41_high39_omission
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
section Bound40
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_40 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 40 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_41 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h41 : @Fintype.card X fX = 41 := by omega
  obtain ⟨ht,hInj,hHigh⟩ := @canonical_order41_failure_profile X fX dX J hJC hJs h41 hJo hJF
  apply hJF
  rw [ht]
  exact @order41_high39_omission X fX dX J hJs h41 ht hInj hHigh

/-- Order-40 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..40 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_40 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 40 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_40 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound40

#print axioms exists_canonical_failure_le_40
#print axioms exists_catalog_counterexample_le_40

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
section Bound39
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_39 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 39 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_40 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h40 : @Fintype.card X fX = 40 := by omega
  exact hJF (@canonical_omission_order40 X fX dX J hJC hJs h40 hJo)

/-- Order-39 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..39 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_39 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 39 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_39 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound39

#print axioms exists_canonical_failure_le_39
#print axioms exists_catalog_counterexample_le_39

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
section Bound38
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_38 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 38 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_39 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h39 : @Fintype.card X fX = 39 := by omega
  exact hJF (@canonical_omission_order39 X fX dX J hJC hJs h39 hJo)

/-- Order-38 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..38 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_38 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 38 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_38 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound38

#print axioms exists_canonical_failure_le_38
#print axioms exists_catalog_counterexample_le_38

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
section Bound37
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

theorem exists_canonical_failure_le_37 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W) (hfail : Fails G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 37 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @Fails X fX dX J ∧ @CanonicalShape X fX dX J ∧ Odd (@countSet X fX dX J).card := by
  obtain ⟨X,fX,dX,J,hX,hBound,hXW,hJC,hJF,hJs,hJo⟩ :=
    exists_canonical_failure_le_38 G hc hn hfail
  refine ⟨X,fX,dX,J,hX,?_ ,hXW,hJC,hJF,hJs,hJo⟩
  by_contra h
  have h38 : @Fintype.card X fX = 38 := by omega
  exact hJF (@canonical_omission_order38 X fX dX J hJC hJs h38 hJo)

/-- Order-37 reduction stated directly with the minimum 2-domination
number. If a counterexample exists, a counterexample of order 3..37 exists.
No finite search of those orders and no proof of the whole conjecture is
asserted. -/
theorem exists_catalog_counterexample_le_37 (G : SimpleGraph W)
    (hc : G.Connected) (hn : 2 < Fintype.card W)
    (hfail : catalogUpperBound G < gammaTwo G) :
    ∃ (X : Type u) (fX : Fintype X) (dX : DecidableEq X) (J : SimpleGraph X),
      2 < @Fintype.card X fX ∧ @Fintype.card X fX ≤ 37 ∧
      @Fintype.card X fX ≤ Fintype.card W ∧ J.Connected ∧
      @catalogUpperBound X fX dX J < gammaTwo J := by
  obtain ⟨X,fX,dX,J,hX,hMax,hN,hJ,hFail,_,_⟩ :=
    exists_canonical_failure_le_37 G hc hn ((fails_iff_gammaTwo_gt G).2 hfail)
  exact ⟨X,fX,dX,J,hX,hMax,hN,hJ,(@fails_iff_gammaTwo_gt X fX dX J).1 hFail⟩

end Bound37

#print axioms exists_canonical_failure_le_37
#print axioms exists_catalog_counterexample_le_37

end Wowii384b.Kernel
