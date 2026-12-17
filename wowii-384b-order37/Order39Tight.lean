import Order39Budget

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forty_cap_support (G : SimpleGraph V) (c : Fin 6 ↪ V) (m : Mask40)
    (hCenter : ∀ j, m j = false → (cutNbrs G (c j)).card=j.val+3 ∧
      G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧
      cutNbrs G (c j) ⊆ highVertices G)
    (hind : ∀ i j, m i = false → m j = false → ¬ G.Adj (c i) (c j)) :
    let C := (caps39Alive m).map c
    let S := C.biUnion (cutNbrs G)
    S ⊆ highVertices G \ C ∧ caps39High m ≤ S.card ∧
    ∀ v ∈ S, v ∉ C ∧ ∃ a ∈ cutNbrs G v, capPromise (cutNbrs G) (highVertices G) C v a := by
  classical
  let C := (caps39Alive m).map c
  let N := cutNbrs G
  let S := C.biUnion N
  have hm (j : Fin 6) (hj : j ∈ caps39Alive m) : m j = false := (mem_filter.mp hj).2
  have hS : S ⊆ highVertices G \ C := by
    intro v hv
    obtain ⟨w,hw,hvw⟩ := mem_biUnion.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    refine mem_sdiff.mpr ⟨(hCenter j (hm j hj)).2.2 hvw,?_⟩
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    exact hind j i (hm j hj) (hm i hi) (mem_cutNbrs.1 hvw)
  refine ⟨hS,?_,?_⟩
  · rcases caps39_largest_center m with hz | ⟨j,hj,hjEq⟩
    · rw [hz]
      exact Nat.zero_le _
    · have hsub : N (c j) ⊆ S := fun _ hx =>
        mem_biUnion.mpr ⟨c j,mem_map.mpr ⟨j,hj,rfl⟩,hx⟩
      have hg := card_le_card hsub
      change (cutNbrs G (c j)).card ≤ S.card at hg
      rw [(hCenter j (hm j hj)).1,← hjEq] at hg
      exact hg
  · intro v hv
    obtain ⟨a,ha,haN⟩ := mem_biUnion.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact ⟨(mem_sdiff.mp (hS hv)).2,c j,mem_cutNbrs.2 (mem_cutNbrs.1 haN).symm,
      Or.inr ⟨mem_map.mpr ⟨j,hj,rfl⟩,cutNbrs_sub_insert_of_simplicial G (c j) v (hCenter j (hm j hj)).2.1 haN⟩⟩

#print axioms forty_cap_support

set_option maxHeartbeats 14000 in
/-- Tight cases have only the necessary one or two low degree-two vertices.
Use them as additional clique centers, or as fixed witnesses in the sample. -/
theorem forty_finish_tight (G : SimpleGraph V) (extra : Bool) (m : Mask40)
    (e : Fin (fortyHigh extra) ≃ (highVertices G : Set V)) (c : Fin 6 ↪ V) (A : Finset V)
    (hP : (highVertices G).card = fortyHigh extra)
    (hAc : A.card = 39-fortyHigh extra) (hAP : Disjoint A (highVertices G))
    (hindA : ∀ a ∈ A, ∀ b ∈ A, a ∉ cutNbrs G b)
    (hLow : ∀ a ∈ A, (cutNbrs G a).card = 2)
    (hA : ∀ a ∈ A, cutNbrs G a ⊆ highVertices G ∧
      G.IsClique (↑(insert a (cutNbrs G a)) : Set V))
    (hAct : ∀ i : Fin (fortyHigh extra), fortyDegree m i.val ≤ (cutNbrs G (e i).val).card)
    (hCH : ∀ j, c j ∈ highVertices G)
    (hCenter : ∀ j, m j = false →
      (cutNbrs G (c j)).card=j.val+3 ∧
      G.IsClique (↑(insert (c j) (cutNbrs G (c j))) : Set V) ∧ cutNbrs G (c j) ⊆ highVertices G)
    (hindC : ∀ i j, m i = false → m j = false → ¬ G.Adj (c i) (c j)) :
    ∃ T : Finset V, CanOmit G T ∧ 20 ≤ T.card := by
  classical
  let P := highVertices G
  let N := cutNbrs G
  let I := caps39Alive m
  let C := I.map c
  let CC := A∪C
  let U := CC.biUnion N
  let S := C.biUnion N
  let h := fortyHigh extra
  let k := fortyK extra m
  have hCP : C ⊆ P := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact hCH j
  have hS := forty_cap_support G c m hCenter hindC
  change S ⊆ P\C ∧ caps39High m ≤ S.card ∧
    (∀ v ∈ S, v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a) at hS
  have hSU : S ⊆ U := by
    intro v hv
    obtain ⟨w,hw,hwx⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨w,mem_union_right _ hw,hwx⟩
  have hm (j : Fin 6) (hj : j ∈ I) : m j = false := (mem_filter.mp hj).2
  have hAll : ∀ v ∈ CC, N v ⊆ P\CC := by
    intro v hv w hw
    rcases mem_union.mp hv with ha | hc
    · have hWP : w ∈ P := (hA v ha).1 hw
      refine mem_sdiff.mpr ⟨hWP,?_⟩
      intro hW
      rcases mem_union.mp hW with hWA | hWC
      · exact hindA w hWA v ha hw
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp hWC
        exact (Finset.disjoint_left.mp hAP) ha
          ((hCenter j (hm j hj)).2.2 (mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm))
    · have hvS : w ∈ S := mem_biUnion.mpr ⟨v,hc,hw⟩
      obtain ⟨hWP,hwC⟩ := mem_sdiff.mp (hS.1 hvS)
      exact mem_sdiff.mpr ⟨hWP,fun h => (mem_union.mp h).elim
        (fun ha => (Finset.disjoint_left.mp hAP) ha hWP) hwC⟩
  have hUP : U ⊆ P\CC := by
    intro v hv
    obtain ⟨w,hw,hwN⟩ := mem_biUnion.mp hv
    exact hAll w hw hwN
  have hcl (v : V) (hv : v ∈ CC) : G.IsClique (↑(N v) : Set V) := by
    intro a ha b hb hab
    rcases mem_union.mp hv with h | h
    · exact (hA v h).2 (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact (hCenter j (hm j hj)).2.1 (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
  have hProm (v : V) (hv : v ∈ U) : v ∉ C ∧ ∃ a ∈ N v, capPromise N P C v a := by
    obtain ⟨w,hwc,hw⟩ := mem_biUnion.mp hv
    rcases mem_union.mp hwc with ha | hc
    · exact ⟨fun h => (mem_sdiff.mp (hUP hv)).2 (mem_union_right _ h),w,
        mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm,Or.inl
          (fun h => (Finset.disjoint_left.mp hAP) ha h)⟩
    · exact hS.2.2 v (mem_biUnion.mpr ⟨w,hc,hw⟩)
  by_cases hBig : fortyNeed extra m ≤ U.card
  · have hscore := (fortyScores extra m).1
    have hh := forty_extend_score h k m ((39-h)*(h-2).choose k)
      (A.card*(h-2).choose k + (∅ : Finset V).card*(h-1).choose k)
      (fortyNeed extra m) U.card
    have hl : (39-h)*(h-2).choose k ≤
        A.card*(h-2).choose k+(∅ : Finset V).card*(h-1).choose k := by
      rw [hAc]
      exact Nat.le_add_right _ _
    have hNum := hh hl hBig hscore
    have hLA : ∀ v ∈ A, (P∩N v).card ≤ 2 := fun v hv =>
      (card_le_card inter_subset_right).trans (hLow v hv).le
    have hAB : Disjoint A (∅ : Finset V) := disjoint_empty_right _
    have hAP' : Disjoint P (A ∪ (∅ : Finset V)) := by
      rw [union_empty]; exact hAP.symm
    have hInd : ∀ a ∈ A ∪ (∅ : Finset V), ∀ b ∈ A ∪ (∅ : Finset V), a ∉ N b := by
      simpa only [union_empty] using hindA
    have hL2 : ∀ v ∈ A ∪ (∅ : Finset V), 2 ≤ (N v).card := by
      rw [union_empty]; exact fun v hv => (hLow v hv).ge
    have hLB : ∀ v ∈ (∅ : Finset V), (P∩N v).card ≤ 1 := by simp
    exact forty_sponsor_omission G extra m P A ∅ C U e hP (hUP.trans sdiff_subset)
      hAB hAP' hInd hL2 hLA hLB hAct hProm hNum
  · have hNot : fortyNeed extra m ≠ caps39High m := by
      intro he
      exact hBig (he.symm ▸ (hS.2.1.trans (card_le_card hSU)))
    have hg := fortySeedSizes m
    have hi : 3 ≤ I.card := by
      cases extra
      · exact (hg.2 hNot).1
      · exact (hg.1 hNot).1
    have hu : if extra then U.card ≤ I.card+2 else U.card ≤ I.card+4 ∧ (I.card=3 → U.card≤6) := by
      cases extra
      · have hs := (hg.2 hNot).2
        have hs1 : fortyNeed false m ≤ I.card+5 := hs.1
        have hN : ¬ fortyNeed false m ≤ U.card := hBig
        exact ⟨by omega,fun hh => by have hh' := hs.2 hh; omega⟩
      · have hs : fortyNeed true m ≤ I.card+3 := (hg.1 hNot).2
        have hN : ¬ fortyNeed true m ≤ U.card := hBig
        change U.card ≤ I.card+2
        exact Nat.le_of_lt_succ ((Nat.lt_of_not_ge hN).trans_le hs)
    exact forty_reserve_omission G extra c I A hP hi hAc hCP hAP hLow
      (fun j hj => (hCenter j (hm j hj)).1) hAll hcl hu

#print axioms forty_finish_tight
end Wowii384b.Kernel
