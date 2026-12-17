import Max35Partner

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def capBlockers (G : SimpleGraph V) (c w : V) : Finset V :=
  ((cutNbrs G c).erase w)\cutNbrs G w

theorem capBlockers_link (G : SimpleGraph V) (c w : V) :
    cutNbrs G c⊆insert w (capBlockers G c w∪cutNbrs G w) := by
  intro a ha
  by_cases he : a=w
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert_of_mem
    by_cases hn : a∈cutNbrs G w
    · exact mem_union_right _ hn
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,ha⟩,hn⟩)

theorem capBlockers_card (G : SimpleGraph V) (c w : V) (hw : w∈cutNbrs G c) :
    (capBlockers G c w).card=((capMissingPairs G c).filter (fun A => w∈A)).card := by
  classical
  let f (z : V) := ({w,z}:Finset V)
  have hF (z : V) (hz : z∈capBlockers G c w) :
      f z∈(capMissingPairs G c).filter (fun A => w∈A) := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hne,hzN⟩ := mem_erase.mp he
    exact mem_filter.mpr ⟨pair_mem_capMissingPairs G c hw hzN (Ne.symm hne)
      (fun h=>hn (mem_cutNbrs.mpr h)),mem_insert_self _ _⟩
  have hImage : (capBlockers G c w).image f=(capMissingPairs G c).filter (fun A=>w∈A) := by
    ext B
    constructor
    · intro hB
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hB
      exact hF z hz
    · intro hB
      obtain ⟨hM,hwB⟩ := mem_filter.mp hB
      have hB0 := mem_powersetCard.mp (mem_sdiff.mp hM).1
      have hE : (B.erase w).card=1 := by rw [card_erase_of_mem hwB,hB0.2]
      obtain ⟨z,hz⟩ := card_eq_one.mp hE
      have hZ := mem_erase.mp (hz.symm ▸ mem_singleton_self z)
      have he : B={w,z} := by rw [←insert_erase hwB,hz]
      refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hZ.1,hB0.1 hZ.2⟩,?_⟩,he.symm⟩
      intro hN
      exact (mem_sdiff.mp hM).2 (he.symm ▸ adj_pair_incident G c w z hw (hB0.1 hZ.2) (mem_cutNbrs.mp hN))
  rw [←hImage]
  symm
  apply card_image_of_injOn
  intro a ha b hb he
  have hna := (mem_erase.mp (mem_sdiff.mp ha).1).1
  have ham : a∈f a := mem_insert_of_mem (mem_singleton_self a)
  have ham' : a∈f b := he ▸ ham
  exact mem_singleton.mp ((mem_insert.mp ham').resolve_left hna)

theorem capBlockers_triangle_lower (G : SimpleGraph V) (c w : V) (hw : w∈cutNbrs G c) :
    ((cutNbrs G c).card-(capBlockers G c w).card).choose 2-
      ((capMissingPairs G c).card-(capBlockers G c w).card) ≤ triangleCount G w := by
  classical
  let N := cutNbrs G c
  let F := capBlockers G c w
  let R := (N.erase w)\F
  let S := insert c R
  let P := S.powersetCard 2
  let J := incidentPairImage G w
  let X := (capMissingPairs G c).filter (fun A=>w∉A)
  have hFN : F⊆N.erase w := sdiff_subset
  have hFc : F.card≤N.card-1 := by
    have h := card_le_card hFN
    rwa [card_erase_of_mem hw] at h
  have hNc : c∉R := fun h=>G.irrefl (mem_cutNbrs.mp (mem_erase.mp (mem_sdiff.mp h).1).2)
  have hSCard : S.card=N.card-F.card := by
    rw [card_insert_of_notMem hNc,card_sdiff_of_subset hFN,card_erase_of_mem hw]
    have hN := card_pos.mpr ⟨w,hw⟩
    change N.card-1-F.card+1=N.card-F.card
    change 0<N.card at hN
    omega
  have hS : S⊆cutNbrs G w := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
    · obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
      by_contra h
      exact h2 (mem_sdiff.mpr ⟨h1,h⟩)
  have hXCard : X.card=(capMissingPairs G c).card-F.card := by
    have h := card_filter_add_card_filter_not (s:=capMissingPairs G c) (p:=fun A=>w∈A)
    rw [←capBlockers_card G c w hw] at h
    change F.card+X.card=(capMissingPairs G c).card at h
    omega
  have hB : P\J⊆X := by
    intro B hB
    obtain ⟨hB0,hB1⟩ := mem_sdiff.mp hB
    have ⟨hBS,hB2⟩ := mem_powersetCard.mp hB0
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hB2
    have ha := hBS (mem_insert_self _ _)
    have hb := hBS (mem_insert_of_mem (mem_singleton_self _))
    have hNo : ¬ G.Adj a b := fun h => hB1 (adj_pair_incident G w a b (hS ha) (hS hb) h)
    have haR : a∈R := by
      rcases mem_insert.mp ha with he | h
      · subst a
        have hbR := (mem_insert.mp hb).resolve_left (Ne.symm hab)
        exact (hNo (mem_cutNbrs.mp (mem_erase.mp (mem_sdiff.mp hbR).1).2)).elim
      · exact h
    have hbR : b∈R := by
      rcases mem_insert.mp hb with he | h
      · subst b
        exact (hNo (mem_cutNbrs.mp (mem_erase.mp (mem_sdiff.mp haR).1).2).symm).elim
      · exact h
    have haN := mem_erase.mp (mem_sdiff.mp haR).1
    have hbN := mem_erase.mp (mem_sdiff.mp hbR).1
    refine mem_filter.mpr ⟨pair_mem_capMissingPairs G c haN.2 hbN.2 hab hNo,?_⟩
    simp [haN.1.symm,hbN.1.symm]
  have hBc := card_le_card hB
  have hP : P.card=(N.card-F.card).choose 2 := by rw [card_powersetCard,hSCard]
  have hI : P.card≤(P\J).card+J.card := by
    have hh := card_filter_add_card_filter_not (s:=P) (p:=fun B=>B∈J)
    have hJ : (P.filter fun B=>B∈J).card≤J.card :=
      card_le_card (fun _ h=> (mem_filter.mp h).2)
    have he : (P.filter fun B=>B∉J)=P\J := by ext; simp [mem_filter,mem_sdiff]
    rw [he] at hh
    omega
  have hj := incidentPairImage_card G w
  change J.card=triangleCount G w at hj
  rw [hP] at hI
  rw [hXCard] at hBc
  change (N.card-F.card).choose 2-((capMissingPairs G c).card-F.card)≤triangleCount G w
  omega

#print axioms capBlockers_card
#print axioms capBlockers_triangle_lower
end Wowii384b.Kernel

