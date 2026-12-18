import OddOrder33SupportGeometry
import OddFragileBudget
import OddAOnlyFinal

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem ordinary_row_minimum (G : SimpleGraph V) (P : Finset V)
    (hP : CanOmit G P) {v : V} (hv : v∈P) : 2≤(cutNbrs G v\P).card := by
  obtain ⟨u,w,hu,hw,hne,ha,hb⟩ := hP v hv
  exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha,hu⟩,
    w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hb,hw⟩,hne⟩

theorem odd_fresh_pair_requires_original_three
    (G : SimpleGraph V) (B : Finset V) (hBase : CanOmit G B)
    (hB : B.card+2=((countSet G).card+1)/2) (hf : Fails G)
    {u v : V} (hu : u∉B) (hv : v∉B) (hne : u≠v)
    (hu3 : 3≤(cutNbrs G u\B).card) (hv3 : 3≤(cutNbrs G v\B).card)
    (hNoFragile : ∀ w∈B, (cutNbrs G w\B).card=2 → ¬G.Adj w u ∧ ¬G.Adj w v) :
    ∃ w∈B, (cutNbrs G w\B).card=3 ∧ G.Adj w u ∧ G.Adj w v := by
  classical
  by_contra hNo
  let R : Finset V := {u,v}
  have hD : Disjoint B R := Finset.disjoint_left.mpr (by
    intro x hx hy
    rw [show x∈R ↔ x=u ∨ x=v by simp [R]] at hy
    exact hy.elim (fun e=>hu (e ▸ hx)) (fun e=>hv (e ▸ hx)))
  have hCard : (B∪R).card=B.card+2 := by rw [card_union_of_disjoint hD,show R.card=2 from card_pair hne]
  apply hf
  refine ⟨B∪R,?_,(hCard.trans hB).ge⟩
  intro x hx
  let N := cutNbrs G x\B
  have hSplit := card_sdiff_add_card_inter N R
  have hLoss : (N∩R).card≤2 := (card_le_card inter_subset_right).trans_eq (card_pair hne)
  have hLess (w : V) (hw : w∈R) (hAdj : ¬G.Adj x w) : (N∩R).card≤1 := by
    have hSub : N∩R⊆R.erase w := by
      intro a ha
      obtain ⟨haN,haR⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨fun e=>hAdj (e ▸ mem_cutNbrs.mp (mem_sdiff.mp haN).1),haR⟩
    exact (card_le_card hSub).trans_eq (by rw [card_erase_of_mem hw,show R.card=2 from card_pair hne])
  have hKeep : 1<(N\R).card := by
    rcases mem_union.mp hx with h|h
    · have hBase2 := ordinary_row_minimum G B hBase h
      change 2≤N.card at hBase2
      by_cases hz : N.card=2
      · obtain ⟨hU,hV⟩ := hNoFragile x h hz
        have hEmpty : N∩R=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨haN,haR⟩ := mem_inter.mp ha
          have had := mem_cutNbrs.mp (mem_sdiff.mp haN).1
          rw [show a∈R ↔ a=u ∨ a=v by simp [R]] at haR
          exact haR.elim (fun e=> hU (e ▸ had)) (fun e=>hV (e ▸ had))
        rw [hEmpty,card_empty] at hSplit
        omega
      · by_cases he : N.card=3
        · have hA : ¬G.Adj x u ∨ ¬G.Adj x v := not_and_or.mp (fun hh=>hNo ⟨x,h,he,hh⟩)
          have h1 := hA.elim (hLess u (mem_insert_self _ _)) (hLess v (mem_insert_of_mem (mem_singleton_self _)))
          omega
        · omega
    · have h3 : 3≤N.card := by
        rw [show x∈R ↔ x=u ∨ x=v by simp [R]] at h
        change 3≤(cutNbrs G x\B).card
        exact h.elim (fun e=>e.symm ▸ hu3) (fun e=>e.symm ▸ hv3)
      have hL := hLess x h (fun h=>h.ne rfl)
      omega
  obtain ⟨a,ha,d,hd,had⟩ := one_lt_card.mp hKeep
  have hGet (w : V) (hw : w∈N\R) : w∉B∪R ∧ G.Adj x w := by
    obtain ⟨hN,hR⟩ := mem_sdiff.mp hw
    obtain ⟨hwa,hwB⟩ := mem_sdiff.mp hN
    exact ⟨fun h=>(mem_union.mp h).elim hwB hR,mem_cutNbrs.mp hwa⟩
  exact ⟨a,d,(hGet a ha).1,(hGet d hd).1,had,(hGet a ha).2,(hGet d hd).2⟩

/-- All unordered two-site selections are covered by old row-three blocker pools. -/
theorem odd_fresh_pair_blocker_cover
    (G : SimpleGraph V) (B S C : Finset V)
    (hBase : CanOmit G B) (hB : B.card+2=((countSet G).card+1)/2) (hf : Fails G)
    (hOut : Disjoint B S) (h3 : ∀ u∈S, 3≤(cutNbrs G u\B).card)
    (hNoFragile : ∀ w∈B, (cutNbrs G w\B).card=2 → ∀ u∈S, ¬G.Adj w u)
    (hRows : ∀ w∈B, (cutNbrs G w\B).card=3 → w∈C) :
    S.card.choose 2≤∑ w∈C, ((cutNbrs G w∩S).card.choose 2) := by
  classical
  have hSub : S.powersetCard 2⊆C.biUnion (fun w=>(cutNbrs G w∩S).powersetCard 2) := by
    intro P hP
    obtain ⟨hPS,hPc⟩ := mem_powersetCard.mp hP
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hPc
    have hu := hPS (mem_insert_self _ _)
    have hv := hPS (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨w,hw,hw3,ha,hb⟩ := odd_fresh_pair_requires_original_three G B hBase hB hf
      (fun h=>Finset.disjoint_left.mp hOut h hu) (fun h=>Finset.disjoint_left.mp hOut h hv)
      hne (h3 u hu) (h3 v hv) (fun w hw h=>⟨hNoFragile w hw h u hu,hNoFragile w hw h v hv⟩)
    refine mem_biUnion.mpr ⟨w,hRows w hw hw3,mem_powersetCard.mpr ⟨?_,hPc⟩⟩
    intro x hx
    rw [mem_insert,mem_singleton] at hx
    exact hx.elim (fun e=>e.symm ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr ha,hu⟩)
      (fun e=>e.symm ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr hb,hv⟩)
  have hI := (card_le_card hSub).trans card_biUnion_le
  simpa only [card_powersetCard] using hI

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def oddOrdinaryOppMarks (G : SimpleGraph V) (c : V→Bool) (q : Bool) : Finset V :=
  (oddEffectiveFragile G c (!q)).biUnion (fun w=>cutNbrs G w∩highSide G c q)

noncomputable def oddOrdinaryFresh (G : SimpleGraph V) (c : V→Bool) (q : Bool) : Finset V :=
  (highSide G c q\oddOrdinaryOppMarks G c q).filter (fun w=>3≤(cutNbrs G w\highSide G c (!q)).card)

/-- In the actual ordinary-only branch, at most five unmarked large-side high
vertices have three neighbors outside the small side. The proof counts exact
original row-three blockers, charging a marked blocker at most one pair. -/
theorem odd_order33_t31_h29_ordinary_fresh_bound
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ v∈oddEffectiveFragile G c q, (cutNbrs G v).card≠4) :
    (oddOrdinaryFresh G c q).card≤5 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let FA := oddEffectiveFragile G c q
  let FB := oddEffectiveFragile G c (!q)
  let F := FA∪FB
  let K := oddOrdinaryOppMarks G c (!q)
  let S := oddOrdinaryFresh G c q
  let C := B.filter (fun v=>(cutNbrs G v\B).card=3)
  let C₀ := C\K
  let C₁ := C∩K
  have hAS : A.card=15 := hA
  have hBS : B.card=14 := by have he := highSide_card_add G c q; change A.card+B.card=_ at he; omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hAomit := highSide_omit G c hMax q
  have hBomit := highSide_omit G c hMax (!q)
  have hDis := highSides_disjoint G c q
  have hFA : FA⊆A := filter_subset _ _
  have hFB : FB⊆B := filter_subset _ _
  have hD (v : V) (hv : v∈F) : (cutNbrs G v).card=3 := by
    rcases mem_union.mp hv with hv|hv
    · have h1 := odd_fragile_degree_at_most_four G c hMax q hv
      have h2 := mem_highVertices.mp (highSide_mem.mp (hFA hv)).1
      have h3 := hNoFour v hv
      omega
    · exact odd_small_fragile_degree_three G c hMax q hAs hF hv
  obtain ⟨x,y,l,hl,him,hx,hy,hxS,hyS,_,hlS,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨hne,hPart,hO,_,_⟩ :=
    odd_order33_t31_h29_fragile_budget G hF hShape hn ht hh c hMax q hA x y l hx hy hl hxS hyS hlS
  have hF2 : F.card≤2 := by
    have hEq : F.filter (fun v=>(cutNbrs G v).card=3)=F := filter_eq_self.mpr hD
    change (F.filter (fun v=>(cutNbrs G v).card=3)).card≤2 at hO
    rwa [hEq] at hO
  have hF1 : 1≤F.card := (card_pos.mpr (hne.mono subset_union_left))
  have hFAC : FA.card≤F.card := card_le_card subset_union_left
  have hK : K=FA.biUnion (fun w=>cutNbrs G w∩B) := by simp [K,oddOrdinaryOppMarks,FA,B]
  have hKC : K.card≤2*FA.card := by
    rw [hK]
    apply card_biUnion_le.trans
    have he (w : V) (hw : w∈FA) : (cutNbrs G w∩B).card≤2 := by
      have hSub : cutNbrs G w∩B⊆cutNbrs G w\A := by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hDis h (mem_inter.mp hv).2⟩
      have hw2 := (mem_filter.mp hw).2
      exact (card_le_card hSub).trans_eq hw2
    simpa only [Finset.sum_const_nat (m:=2) (fun _ _=>rfl),Nat.mul_comm] using sum_le_sum (s:=FA) he
  have hRegB (w : V) (hw : w∈B) (hNK : w∉K) : (cutNbrs G w∩B).card≤1 := by
    by_contra hn
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (by omega : 1<(cutNbrs G w∩B).card)
    have hOut {r : V} (hr : r∈B) : r∉A := fun h=>Finset.disjoint_left.mp hDis h hr
    have hwu := mem_cutNbrs.mp (mem_inter.mp hu).1
    have hwv := mem_cutNbrs.mp (mem_inter.mp hv).1
    refine odd_regular_add_one_failure G A hAomit hF hAs (hOut hw)
      (hOut (mem_inter.mp hu).2) (hOut (mem_inter.mp hv).2) hwu.ne.symm hwv.ne.symm hne hwu hwv ?_
    intro r hr had
    have h2 := ordinary_row_minimum G A hAomit hr
    have hNot : (cutNbrs G r\A).card≠2 := by
      intro hEq
      exact hNK (hK.symm ▸ mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hEq⟩,
        mem_inter.mpr ⟨mem_cutNbrs.mpr had,hw⟩⟩)
    omega
  have hLow (w : V) (hw : w∈C₀) : triangleCount G w≤6 := by
    obtain ⟨hwC,hN⟩ := mem_sdiff.mp hw
    obtain ⟨hwB,h3⟩ := mem_filter.mp hwC
    have hM := hRegB w hwB hN
    have he := card_sdiff_add_card_inter (cutNbrs G w) B
    change (cutNbrs G w\B).card=3 at h3
    exact (triangleCount_le_choose_cutNbrs G w).trans
      ((Nat.choose_le_choose 2 (by omega : (cutNbrs G w).card≤4)).trans_eq (by decide))
  have hC0Dis : Disjoint C₀ F := by
    apply Finset.disjoint_left.mpr
    intro w hC hF
    obtain ⟨hwB,h3⟩ := mem_filter.mp (mem_sdiff.mp hC).1
    change (cutNbrs G w\B).card=3 at h3
    rcases mem_union.mp hF with hh|hh
    · exact Finset.disjoint_left.mp hDis (hFA hh) hwB
    · have h2 := (mem_filter.mp hh).2
      change (cutNbrs G w\B).card=2 at h2
      omega
  have hLsub : C₀∪F⊆(highVertices G).filter (fun v=>triangleCount G v≤6) := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact mem_filter.mpr ⟨(highSide_mem.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).1,hLow w hw⟩
    · have he := (triangleCount_le_choose_cutNbrs G w)
      rw [hD w hw] at he
      have hb : (3:ℕ).choose 2=3 := by decide
      rw [hb] at he
      have hH : w∈highVertices G := (mem_union.mp hw).elim
        (fun h=>(highSide_mem.mp (hFA h)).1) (fun h=>(highSide_mem.mp (hFB h)).1)
      exact mem_filter.mpr ⟨hH,by omega⟩
  have hC0 := (card_le_card hLsub).trans (odd_canonical_high_cutoff_light_card G hShape (by omega) (by omega) 6)
  rw [card_union_of_disjoint hC0Dis] at hC0
  have hSC (u : V) (hu : u∈S) : u∈A ∧ 3≤(cutNbrs G u\B).card :=
    ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩
  have hSDis : Disjoint B S := hDis.symm.mono_right (fun _ hu=>(hSC _ hu).1)
  have hFreshNo (w : V) (hw : w∈B) (h2 : (cutNbrs G w\B).card=2) (u : V) (hu : u∈S) :
      ¬G.Adj w u := by
    intro had
    have hMark : u∈oddOrdinaryOppMarks G c q := mem_biUnion.mpr
      ⟨w,mem_filter.mpr ⟨hw,h2⟩,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(hSC u hu).1⟩⟩
    exact (mem_sdiff.mp (mem_filter.mp hu).1).2 hMark
  have hPair := odd_fresh_pair_blocker_cover G B S C hBomit hBs hF hSDis
    (fun u hu=>(hSC u hu).2) hFreshNo (fun w hw h=>mem_filter.mpr ⟨hw,h⟩)
  let fn := fun (w : V)=>(cutNbrs G w∩S).card.choose 2
  have hCap₀ (w : V) (hw : w∈C₀) : fn w≤3 := by
    obtain ⟨hwB,h3⟩ := mem_filter.mp (mem_sdiff.mp hw).1
    have hSub : cutNbrs G w∩S⊆cutNbrs G w\B := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun h=>Finset.disjoint_left.mp hSDis h (mem_inter.mp hv).2⟩
    exact (Nat.choose_le_choose 2 ((card_le_card hSub).trans_eq h3)).trans_eq (by decide)
  have hCap₁ (w : V) (hw : w∈C₁) : fn w≤1 := by
    obtain ⟨hwC,hwK⟩ := mem_inter.mp hw
    obtain ⟨hwB,h3⟩ := mem_filter.mp hwC
    rw [hK] at hwK
    obtain ⟨a,ha,hwN⟩ := mem_biUnion.mp hwK
    have haN := mem_cutNbrs.mp (mem_inter.mp hwN).1
    have haD := hD a (mem_union_left _ ha)
    have haS : a∉S := by
      intro hh
      have hS := (hSC a hh).2
      have hCount := card_sdiff_add_card_inter (cutNbrs G a) B
      have hOne := card_pos.mpr ⟨w,hwN⟩
      omega
    have haRow : a∈cutNbrs G w\B := mem_sdiff.mpr ⟨mem_cutNbrs.mpr haN.symm,
      fun h=>Finset.disjoint_left.mp hDis (hFA ha) h⟩
    have hSub : cutNbrs G w∩S⊆(cutNbrs G w\B).erase a := by
      intro v hv
      obtain ⟨hvN,hvS⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e=>haS (e ▸ hvS),mem_sdiff.mpr ⟨hvN,fun h=>Finset.disjoint_left.mp hSDis h hvS⟩⟩
    have he := card_le_card hSub
    rw [card_erase_of_mem haRow,h3] at he
    exact (Nat.choose_le_choose 2 he).trans_eq (by decide)
  have hCDis : Disjoint C₀ C₁ := Finset.disjoint_left.mpr (fun _ h h'=>(mem_sdiff.mp h).2 (mem_inter.mp h').2)
  have hCeq : C₀∪C₁=C := by ext v; simp only [C₀,C₁,mem_union,mem_sdiff,mem_inter]; tauto
  have hSum₀ : (∑ w∈C₀,fn w)≤3*C₀.card := by
    simpa only [Finset.sum_const_nat (m:=3) (fun _ _=>rfl),Nat.mul_comm] using sum_le_sum (s:=C₀) hCap₀
  have hSum₁ : (∑ w∈C₁,fn w)≤C₁.card := by
    simpa only [Finset.sum_const_nat (m:=1) (fun _ _=>rfl),mul_one] using sum_le_sum (s:=C₁) hCap₁
  have hC1 : C₁.card≤2*FA.card := (card_le_card (inter_subset_right : C₁⊆K)).trans hKC
  change S.card.choose 2≤∑ w∈C,fn w at hPair
  rw [←hCeq,sum_union hCDis] at hPair
  change S.card≤5
  by_contra hn
  have h15 := Nat.choose_le_choose 2 (by omega : 6≤S.card)
  have hEq : (6:ℕ).choose 2=15 := by decide
  omega

#print axioms odd_fresh_pair_requires_original_three
#print axioms odd_fresh_pair_blocker_cover
#print axioms odd_order33_t31_h29_ordinary_fresh_bound

end Wowii384b.Kernel
