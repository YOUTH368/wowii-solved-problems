/- SPDX-License-Identifier: MIT -/
import ThreeMBlocks
import Mathlib.Data.Finset.Card

namespace ThreeMAllocation
open Finset ThreeMBlocks

theorem partition_empty (n : ℕ) : Partition n ∅ := by
  refine ⟨∅,by simp,by simp,by simp⟩

theorem partition_singleBlock {n : ℕ} {X : Finset ℕ} (h : GoodBlock n X) :
    Partition n X := by
  refine ⟨{X},by simp,?_,?_⟩
  · intro B hB
    simpa using (mem_singleton.mp hB ▸ h)
  · intro A hA B hB hne
    exact (hne ((mem_singleton.mp hA).trans (mem_singleton.mp hB).symm)).elim

theorem partition_union {n : ℕ} {X Y : Finset ℕ} (hX : Partition n X)
    (hY : Partition n Y) (hXY : Disjoint X Y) : Partition n (X ∪ Y) := by
  obtain ⟨T,hT,hGT,hDT⟩ := hX
  obtain ⟨S,hS,hGS,hDS⟩ := hY
  have hTX : ∀ A ∈ T, A ⊆ X := by
    intro A hA x hx
    rw [← hT]
    exact mem_biUnion.mpr ⟨A,hA,hx⟩
  have hSY : ∀ A ∈ S, A ⊆ Y := by
    intro A hA x hx
    rw [← hS]
    exact mem_biUnion.mpr ⟨A,hA,hx⟩
  refine ⟨T∪S,by rw [union_biUnion,hT,hS],?_,?_⟩
  · intro A hA
    rcases mem_union.mp hA with ha|ha
    · exact hGT _ ha
    · exact hGS _ ha
  · intro A hA B hB hne
    rcases mem_union.mp hA with ha|ha <;> rcases mem_union.mp hB with hb|hb
    · exact hDT _ ha _ hb hne
    · exact hXY.mono (hTX _ ha) (hSY _ hb)
    · exact hXY.symm.mono (hSY _ ha) (hTX _ hb)
    · exact hDS _ ha _ hb hne

structure Compatible (n : ℕ) (A B U : Finset ℕ) : Prop where
  disjAB : Disjoint A B
  disjAU : Disjoint A U
  disjBU : Disjoint B U
  pairAB : ∀ a∈A, ∀ b∈B, GoodBlock n {a,b}
  pairAU : ∀ a∈A, ∀ u∈U, GoodBlock n {a,u}
  pairBU : ∀ b∈B, ∀ u∈U, GoodBlock n {b,u}
  tripleB : ∀ a∈A, ∀ c∈A, ∀ b∈B, a≠c → GoodBlock n {b,a,c}
  tripleU : ∀ a∈A, ∀ c∈A, ∀ u∈U, a≠c → GoodBlock n {u,a,c}
  singleU : ∀ u∈U, GoodBlock n {u}

theorem Compatible.restrict {n : ℕ} {A B U A' B' U' : Finset ℕ}
    (h : Compatible n A B U) (hA : A' ⊆ A) (hB : B' ⊆ B) (hU : U' ⊆ U) :
    Compatible n A' B' U' := by
  refine ⟨h.disjAB.mono hA hB,h.disjAU.mono hA hU,h.disjBU.mono hB hU,?_,?_,?_,?_,?_,?_⟩
  · exact fun a ha b hb => h.pairAB a (hA ha) b (hB hb)
  · exact fun a ha u hu => h.pairAU a (hA ha) u (hU hu)
  · exact fun b hb u hu => h.pairBU b (hB hb) u (hU hu)
  · exact fun a ha c hc b hb hn => h.tripleB a (hA ha) c (hA hc) b (hB hb) hn
  · exact fun a ha c hc u hu hn => h.tripleU a (hA ha) c (hA hc) u (hU hu) hn
  · exact fun u hu => h.singleU u (hU hu)

theorem sdiff_cover (A B U Q : Finset ℕ) (hQ : Q ⊆ (A∪B)∪U) :
    (((A\Q)∪(B\Q))∪(U\Q))∪Q = (A∪B)∪U := by
  ext x
  simp only [mem_union,mem_sdiff]
  by_cases hx : x∈Q
  · simp [hx,show x∈A ∨ x∈B ∨ x∈U from by
      have := hQ hx
      simpa [or_assoc] using this,or_assoc]
  · simp [hx]

theorem sdiff_block_disjoint (A B U Q : Finset ℕ) :
    Disjoint (((A\Q)∪(B\Q))∪(U\Q)) Q := by
  rw [disjoint_union_left,disjoint_union_left]
  exact ⟨⟨sdiff_disjoint,sdiff_disjoint⟩,sdiff_disjoint⟩

/-- Exact supply allocation. B centres receive 1 or 2 A vertices unless paired
with a unit; remaining units can receive 1 or 2 A vertices or be singletons. -/
theorem allocate_generic (n : ℕ) (A B U : Finset ℕ) (h : Compatible n A B U)
    (h1 : A.card ≤ 2*(B.card+U.card)) (h2 : B.card ≤ A.card+U.card) :
    Partition n ((A∪B)∪U) := by
  suffices aux : ∀ t : ℕ, ∀ A B U : Finset ℕ, Compatible n A B U →
      A.card≤2*(B.card+U.card) → B.card≤A.card+U.card →
      A.card+B.card+U.card=t → Partition n ((A∪B)∪U) by
    exact aux _ A B U h h1 h2 rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro A B U h h1 h2 ht
    have step (Q : Finset ℕ) (hQ : Q⊆(A∪B)∪U) (hgood : GoodBlock n Q)
        (hs : (A\Q).card+(B\Q).card+(U\Q).card<t)
        (hc1 : (A\Q).card≤2*((B\Q).card+(U\Q).card))
        (hc2 : (B\Q).card≤(A\Q).card+(U\Q).card) : Partition n ((A∪B)∪U) := by
      have hpart := ih _ hs (A\Q) (B\Q) (U\Q)
        (h.restrict sdiff_subset sdiff_subset sdiff_subset) hc1 hc2 rfl
      rw [←sdiff_cover A B U Q hQ]
      exact partition_union hpart (partition_singleBlock hgood) (sdiff_block_disjoint A B U Q)
    by_cases hb0 : B.Nonempty
    · obtain ⟨b,hb⟩ := hb0
      have hbpos := card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
      have hbA := disjoint_left.mp h.disjAB.symm hb
      have hbU := disjoint_left.mp h.disjBU hb
      by_cases ha0 : A.Nonempty
      · obtain ⟨a,ha⟩ := ha0
        have hapos := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
        have haB := disjoint_left.mp h.disjAB ha
        have haU := disjoint_left.mp h.disjAU ha
        have hab : a≠b := fun he => haB (he.symm ▸ hb)

        have hab_sym := Ne.symm hab
        by_cases hsat : A.card=2*(B.card+U.card)
        · have hacard : 1<A.card := by omega
          obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp hacard
          have hca := Ne.symm hac
          have haB := disjoint_left.mp h.disjAB ha
          have hcB := disjoint_left.mp h.disjAB hc
          have haU := disjoint_left.mp h.disjAU ha
          have hcU := disjoint_left.mp h.disjAU hc
          have hab : a≠b := fun he => haB (he.symm ▸ hb)

          have hab_sym := Ne.symm hab
          have hcb : c≠b := fun he => hcB (he.symm ▸ hb)
          have hcb_sym := Ne.symm hcb
          refine step {b,a,c} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> simp_all) (h.tripleB a ha c hc b hb hac) ?_ ?_ ?_
          all_goals
            simp only [sdiff_insert,sdiff_singleton_eq_erase]
            simp [*]; omega
        · refine step {a,b} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> simp_all) (h.pairAB a ha b hb) ?_ ?_ ?_
          all_goals
            simp only [sdiff_insert,sdiff_singleton_eq_erase]
            simp [*]; omega
      · have haE : A=∅ := not_nonempty_iff_eq_empty.mp ha0
        have haCard : A.card=0 := by simp [haE]
        have hu : U.Nonempty := card_pos.mp (by simp [haE] at h2; omega)
        obtain ⟨u,hu⟩ := hu
        have hupos := card_pos.mpr (show U.Nonempty from ⟨u,hu⟩)
        have huB := disjoint_left.mp h.disjBU.symm hu
        have hbu : b≠u := fun he => hbU (he.symm ▸ hu)

        have hbu_sym := Ne.symm hbu
        refine step {b,u} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> simp_all) (h.pairBU b hb u hu) ?_ ?_ ?_
        all_goals
          simp only [sdiff_insert,sdiff_singleton_eq_erase]
          simp [*] <;> omega
    · have hbE : B=∅ := not_nonempty_iff_eq_empty.mp hb0
      have hbCard : B.card=0 := by simp [hbE]
      by_cases hu0 : U.Nonempty
      · obtain ⟨u,hu⟩ := hu0
        have hupos := card_pos.mpr (show U.Nonempty from ⟨u,hu⟩)
        have huA := disjoint_left.mp h.disjAU.symm hu
        by_cases ha0 : A.Nonempty
        · obtain ⟨a,ha⟩ := ha0
          have hapos := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
          have haU := disjoint_left.mp h.disjAU ha
          have hau : a≠u := fun he => haU (he.symm ▸ hu)

          have hau_sym := Ne.symm hau
          by_cases hsat : A.card=2*(B.card+U.card)
          · have hacard : 1<A.card := by omega
            obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp hacard
            have hca := Ne.symm hac
            have haU := disjoint_left.mp h.disjAU ha
            have hcU := disjoint_left.mp h.disjAU hc
            have hau : a≠u := fun he => haU (he.symm ▸ hu)

            have hau_sym := Ne.symm hau
            have hcu : c≠u := fun he => hcU (he.symm ▸ hu)
            have hcu_sym := Ne.symm hcu
            refine step {u,a,c} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> simp_all) (h.tripleU a ha c hc u hu hac) ?_ ?_ ?_
            all_goals
              simp only [sdiff_insert,sdiff_singleton_eq_erase]
              simp [*] <;> omega
          · refine step {a,u} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> simp_all) (h.pairAU a ha u hu) ?_ ?_ ?_
            all_goals
              simp only [sdiff_insert,sdiff_singleton_eq_erase]
              simp [*] <;> omega
        · have haE : A=∅ := not_nonempty_iff_eq_empty.mp ha0
          refine step {u} (by simp [hu]) (h.singleU u hu) ?_ ?_ ?_
          all_goals
            simp only [sdiff_singleton_eq_erase]
            simp [*] <;> omega
      · have huE : U=∅ := not_nonempty_iff_eq_empty.mp hu0
        have haE : A=∅ := by simpa [hbE,huE] using h1
        simpa [haE,hbE,huE] using partition_empty n

theorem allocate_ABU (n : ℕ) (A B U : Finset ℕ)
    (hAB : Disjoint A B) (hAU : Disjoint A U) (hBU : Disjoint B U)
    (ha : ∀ a∈A,n.gcd a=3) (hb : ∀ b∈B,b.Coprime 3)
    (hu : ∀ u∈U,n.Coprime u) (h3 : 3∣n)
    (h1 : A.card≤2*(B.card+U.card)) (h2 : B.card≤A.card+U.card) :
    Partition n ((A∪B)∪U) := by
  apply allocate_generic n A B U _ h1 h2
  refine ⟨hAB,hAU,hBU,?_,?_,?_,?_,?_,?_⟩
  · intro a haa b hbb
    right; left
    refine ⟨a,b,fun he => (disjoint_left.mp hAB haa) (he.symm ▸ hbb),rfl,?_⟩
    rw [←Nat.gcd_assoc,ha a haa]
    exact (hb b hbb).symm.gcd_eq_one
  · intro a haa u huu
    right; left
    exact ⟨a,u,fun he => (disjoint_left.mp hAU haa) (he.symm ▸ huu),rfl,
      ((hu u huu).gcd_right a).gcd_eq_one⟩
  · intro b hbb u huu
    right; left
    exact ⟨b,u,fun he => (disjoint_left.mp hBU hbb) (he.symm ▸ huu),rfl,
      ((hu u huu).gcd_right b).gcd_eq_one⟩
  · intro a haa c hcc b hbb hac
    right; right; left
    exact ⟨b,a,c,3,fun he => (disjoint_left.mp hAB.symm hbb) (he.symm ▸ haa),
      fun he => (disjoint_left.mp hAB.symm hbb) (he.symm ▸ hcc),hac,rfl,ha a haa,ha c hcc,hb b hbb⟩
  · intro a haa c hcc u huu hac
    right; right; left
    exact ⟨u,a,c,3,fun he => (disjoint_left.mp hAU.symm huu) (he.symm ▸ haa),
      fun he => (disjoint_left.mp hAU.symm huu) (he.symm ▸ hcc),hac,rfl,ha a haa,ha c hcc,
      (hu u huu).symm.coprime_dvd_right h3⟩
  · intro u huu
    exact Or.inl ⟨u,rfl,hu u huu⟩

#print axioms partition_empty
#print axioms partition_singleBlock
#print axioms partition_union
#print axioms Compatible.restrict
#print axioms sdiff_cover
#print axioms sdiff_block_disjoint
#print axioms allocate_generic
#print axioms allocate_ABU
end ThreeMAllocation
