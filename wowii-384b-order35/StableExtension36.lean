import Order36Final

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canOmit_iff_card_retained (G : SimpleGraph V) (S : Finset V) :
    CanOmit G S ↔ ∀ w∈S, 2≤(cutNbrs G w\S).card := by
  constructor
  · intro h w hw
    obtain ⟨x,y,hx,hy,hne,ex,ey⟩ := h w hw
    exact one_lt_card_iff_nontrivial.mpr ⟨x,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ex,hx⟩,
      y,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ey,hy⟩,hne⟩
  · intro h w hw
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card_iff_nontrivial.mp (h w hw)
    exact ⟨x,y,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2,hne,
      mem_cutNbrs.mp (mem_sdiff.mp hx).1,mem_cutNbrs.mp (mem_sdiff.mp hy).1⟩

noncomputable def tightOmitted (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.filter (fun w => (cutNbrs G w\S).card=2)

noncomputable def blockedExtension (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (tightOmitted G S).biUnion (fun w => cutNbrs G w\S)

theorem blockedExtension_card (G : SimpleGraph V) (S : Finset V) :
    (blockedExtension G S).card≤2*(tightOmitted G S).card := by
  unfold blockedExtension
  refine card_biUnion_le.trans ?_
  have h : ∑ w ∈ tightOmitted G S,(cutNbrs G w\S).card =
      ∑ _w ∈ tightOmitted G S,(2:ℕ) :=
    sum_congr rfl (fun _ hw => (mem_filter.mp hw).2)
  rw [h]
  simp [Nat.mul_comm]

theorem canOmit_insert_iff (G : SimpleGraph V) (S : Finset V) (v : V)
    (hS : CanOmit G S) :
    CanOmit G (insert v S) ↔
      2≤(cutNbrs G v\S).card ∧ v∉blockedExtension G S := by
  classical
  have hReplace (w : V) :
      cutNbrs G w\insert v S=(cutNbrs G w\S).erase v := by
    ext z
    simp only [mem_sdiff,mem_insert,not_or,mem_erase]
    tauto
  have hSelf : v∉cutNbrs G v\S := fun h => G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp h).1)
  constructor
  · intro h
    have h' := (canOmit_iff_card_retained G _).mp h
    refine ⟨?_,?_⟩
    · have hf := h' v (mem_insert_self _ _)
      rwa [hReplace,erase_eq_of_notMem hSelf] at hf
    · intro hm
      obtain ⟨w,hw,hvw⟩ := mem_biUnion.mp hm
      have hf := h' w (mem_insert_of_mem (mem_filter.mp hw).1)
      rw [hReplace,card_erase_of_mem hvw,(mem_filter.mp hw).2] at hf
      omega
  · rintro ⟨hs,hn⟩
    apply (canOmit_iff_card_retained G _).mpr
    intro w hw
    rw [hReplace]
    rcases mem_insert.mp hw with he | hw
    · subst w
      rwa [erase_eq_of_notMem hSelf]
    · have hbase := (canOmit_iff_card_retained G _).mp hS w hw
      by_cases hN : v∈cutNbrs G w\S
      · rw [card_erase_of_mem hN]
        have hNot : (cutNbrs G w\S).card≠2 := fun he =>
          hn (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,he⟩,hN⟩)
        omega
      · rwa [erase_eq_of_notMem hN]

theorem exists_omission_extension (G : SimpleGraph V) (S Q : Finset V)
    (hS : CanOmit G S) (hQ : ∀ v∈Q, v∉S ∧ 2≤(cutNbrs G v\S).card)
    (hcard : 2*(tightOmitted G S).card<Q.card) :
    ∃ v∈Q, v∉S ∧ CanOmit G (insert v S) := by
  classical
  have hn : ¬Q⊆blockedExtension G S :=
    fun h => ((card_le_card h).trans (blockedExtension_card G S)).not_gt hcard
  obtain ⟨v,hv,hn⟩ := not_subset.mp hn
  exact ⟨v,hv,(hQ v hv).1,(canOmit_insert_iff G S v hS).mpr ⟨(hQ v hv).2,hn⟩⟩

theorem stable_cut_tight_degree_le_four (G : SimpleGraph V) (c : V → Bool) (b : Bool)
    (hstable : ∀ w, (cutNbrs G w).card≤2*(crossNbrs G c w).card)
    (w : V) (hw : w∈tightOmitted G (highSide G c b)) :
    3≤(cutNbrs G w).card ∧ (cutNbrs G w).card≤4 := by
  classical
  obtain ⟨hH,hT⟩ := mem_filter.mp hw
  have hColor : c w=b := (mem_filter.mp hH).2
  have hN : crossNbrs G c w ⊆ cutNbrs G w\highSide G c b := by
    intro x hx
    obtain ⟨he,hn⟩ := mem_crossNbrs.mp hx
    exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr he,fun hz =>
      hn (hColor.trans (mem_filter.mp hz).2.symm)⟩
  have h2 := card_le_card hN
  rw [hT] at h2
  exact ⟨mem_highVertices.mp (mem_filter.mp hH).1,(hstable w).trans (by omega)⟩

noncomputable def smallHigh (G : SimpleGraph V) : Finset V :=
  (highVertices G).filter (fun v => (cutNbrs G v).card≤4)

theorem smallHigh_counted_by_diversity (G : SimpleGraph V) :
    (countSet G).card + (smallHigh G).card≤(highVertices G).card+7 := by
  classical
  let P := highVertices G\smallHigh G
  have hSub : countSet G ⊆ (Finset.range 7) ∪ P.image (triangleCount G) := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    by_cases hv : v∈P
    · exact mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩)
    · apply mem_union_left _
      apply mem_range.mpr
      have hD : (cutNbrs G v).card≤4 := by
        by_contra h
        exact hv (mem_sdiff.mpr ⟨mem_highVertices.mpr (by omega),fun hv => h (mem_filter.mp hv).2⟩)
      have hc := (triangleCount_le_choose_cutNbrs G v).trans (Nat.choose_le_choose 2 hD)
      exact hc.trans_lt (by decide)
  have hSm : smallHigh G ⊆ highVertices G := filter_subset _ _
  have hP : P.card=(highVertices G).card-(smallHigh G).card := card_sdiff_of_subset hSm
  have hBound := (card_le_card hSub).trans (card_union_le _ _)
  have hi : (P.image (triangleCount G)).card≤P.card := card_image_le
  rw [card_range] at hBound
  have hSmall := card_le_card hSm
  omega

theorem stable_cut_diversity_extension (G : SimpleGraph V) (c : V → Bool) (b : Bool)
    (hstable : ∀ w, (cutNbrs G w).card≤2*(crossNbrs G c w).card)
    (Q : Finset V)
    (hQ : ∀ v∈Q, v∉highSide G c b ∧ 2≤(cutNbrs G v\highSide G c b).card)
    (hcard : 2*((highVertices G).card+7-(countSet G).card)<Q.card) :
    ∃ v∈Q, v∉highSide G c b ∧ CanOmit G (insert v (highSide G c b)) := by
  classical
  have hS : tightOmitted G (highSide G c b) ⊆ smallHigh G := by
    intro w hw
    have hd := stable_cut_tight_degree_le_four G c b hstable w hw
    exact mem_filter.mpr ⟨mem_highVertices.mpr hd.1,hd.2⟩
  have hs := card_le_card hS
  have hd := smallHigh_counted_by_diversity G
  apply exists_omission_extension G _ Q (canOmit_highSide G c b hstable) hQ
  omega

theorem stable_cut_failure_extension_bound (G : SimpleGraph V) (c : V → Bool) (b : Bool)
    (hstable : ∀ w, (cutNbrs G w).card≤2*(crossNbrs G c w).card) (hFail : Fails G)
    (hClose : ((countSet G).card+1)/2≤(highSide G c b).card+1) (Q : Finset V)
    (hQ : ∀ v∈Q, v∉highSide G c b ∧ 2≤(cutNbrs G v\highSide G c b).card) :
    Q.card≤2*((highVertices G).card+7-(countSet G).card) := by
  by_contra h
  obtain ⟨v,_,hv,hO⟩ := stable_cut_diversity_extension G c b hstable Q hQ (by omega)
  apply hFail
  exact ⟨insert v (highSide G c b),hO,(card_insert_of_notMem hv).symm ▸ hClose⟩

#print axioms canOmit_insert_iff
#print axioms exists_omission_extension
#print axioms stable_cut_tight_degree_le_four
#print axioms stable_cut_diversity_extension
#print axioms stable_cut_failure_extension_bound
end Wowii384b.Kernel
