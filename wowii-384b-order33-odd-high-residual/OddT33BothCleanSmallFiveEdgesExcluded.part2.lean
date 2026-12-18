    (hMate : ∀ b∈M,∃ d∈M,G.Adj b d)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hCleanA : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    (L R : Finset V) (hLM : L⊆M) (hRM : R⊆M)
    (hLR : Disjoint L R)
    (hAdj : ∀ b∈L, ∀ d∈R, ¬G.Adj b d)
    (hCommon : ∀ b∈L, ∀ d∈R, ∃ v∈A,G.Adj b v ∧ G.Adj d v) :
    ∀ p∈L.product R, 2≤(by classical exact ((A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)).filter
      (fun a=>G.Adj a p.1 ∧ G.Adj a p.2)).card) := by
  classical
  intro p hp
  obtain ⟨hbL,hdR⟩ := mem_product.mp hp
  obtain ⟨e,he,hbe⟩ := hMate _ (hLM hbL)
  obtain ⟨f,hf,hdf⟩ := hMate _ (hRM hdR)
  obtain ⟨v,hv,hbv,hdv⟩ := hCommon _ hbL _ hdR
  have hbd : p.1≠p.2 := fun h=>Finset.disjoint_left.mp hLR hbL (h.symm ▸ hdR)
  have hed : e≠p.2 := fun h=>hAdj _ hbL _ hdR (h ▸ hbe)
  have hfb : f≠p.1 := fun h=>hAdj _ hbL _ hdR (h ▸ hdf).symm
  have h := oddu_two_omission_pair_blockers G A B hDis hF hSize hCleanA
    (hMB (hLM hbL)) (hMB (hRM hdR)) (hMB he) (hMB hf) hbe hdf hbd hed hfb hv hbv hdv
  apply h.trans (card_le_card ?_)
  intro a ha
  obtain ⟨haP,hab,had⟩ := mem_filter.mp ha
  obtain ⟨haA,ha3⟩ := mem_filter.mp haP
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨haA,ha3,p.1,hLM hbL,hab⟩,hab,had⟩

private theorem oddu_bipartite_demand_global (G : SimpleGraph V) (A B M : Finset V)
    (hDis : Disjoint A B) (hMB : M⊆B)
    (hMate : ∀ b∈M,∃ d∈M,G.Adj b d)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hCleanA : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    (L R : Finset V) (hLM : L⊆M) (hRM : R⊆M) (hLR : Disjoint L R)
    (hAdj : ∀ b∈L, ∀ d∈R, ¬G.Adj b d)
    (hCommon : ∀ b∈L, ∀ d∈R, ∃ v∈A,G.Adj b v ∧ G.Adj d v) :
    2*(L.card*R.card)≤2*(by classical exact (A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)).card) := by
  classical
  let P := A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)
  let W := L.product R
  have hCols : ∀ p∈W, 2≤(P.filter (fun a=>G.Adj a p.1 ∧ G.Adj a p.2)).card :=
    oddu_demand_columns G A B M hDis hMB hMate hF hSize hCleanA L R hLM hRM hLR hAdj hCommon
  have hRows : ∀ a∈P,(W.filter (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)).card≤2 := by
    intro a ha
    exact oddu_product_rows_cap G a L R A hLR (hDis.symm.mono (hLM.trans hMB) Subset.rfl)
      (hDis.symm.mono (hRM.trans hMB) Subset.rfl) (mem_filter.mp ha).2.1.le
  have hC := oddu_incidence_budget P W (fun a p=>G.Adj a p.1 ∧ G.Adj a p.2) 2 hRows hCols
  have hWC : W.card=L.card*R.card := Finset.card_product _ _
  rwa [hWC] at hC

private theorem oddu_tripartite_demand_global (G : SimpleGraph V) (A B M : Finset V)
    (hDis : Disjoint A B) (hMB : M⊆B)
    (hMate : ∀ b∈M,∃ d∈M,G.Adj b d)
    (hF : Fails G) (hSize : A.card+1=((countSet G).card+1)/2)
    (hCleanA : ∀ a∈A,3≤((cutNbrs G a)\A).card)
    (L R S : Finset V) (hLM : L⊆M) (hRM : R⊆M) (hSM : S⊆M)
    (hL : L.card=2) (hR : R.card=2) (hS : S.card=2)
    (hLR : Disjoint L R) (hLS : Disjoint L S) (hRS : Disjoint R S)
    (hAdjLR : ∀ b∈L, ∀ d∈R, ¬G.Adj b d)
    (hAdjLS : ∀ b∈L, ∀ d∈S, ¬G.Adj b d)
    (hAdjRS : ∀ b∈R, ∀ d∈S, ¬G.Adj b d)
    (hCL : ∀ b∈L, ∀ d∈R, ∃ v∈A,G.Adj b v ∧ G.Adj d v)
    (hCS : ∀ b∈L, ∀ d∈S, ∃ v∈A,G.Adj b v ∧ G.Adj d v)
    (hCR : ∀ b∈R, ∀ d∈S, ∃ v∈A,G.Adj b v ∧ G.Adj d v) :
    24≤3*(by classical exact (A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)).card) := by
  classical
  let P := A.filter (fun a=>((cutNbrs G a)\A).card=3 ∧ ∃ b∈M,G.Adj a b)
  let W := (L.product R)∪(L.product S)∪(R.product S)
  have hCols : ∀ p∈W, 2≤(P.filter (fun a=>G.Adj a p.1 ∧ G.Adj a p.2)).card := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · exact oddu_demand_columns G A B M hDis hMB hMate hF hSize hCleanA L R hLM hRM hLR hAdjLR hCL p h
      · exact oddu_demand_columns G A B M hDis hMB hMate hF hSize hCleanA L S hLM hSM hLS hAdjLS hCS p h
    · exact oddu_demand_columns G A B M hDis hMB hMate hF hSize hCleanA R S hRM hSM hRS hAdjRS hCR p h
  have hRows : ∀ a∈P,(W.filter (fun p=>G.Adj a p.1 ∧ G.Adj a p.2)).card≤3 := by
    intro a ha
    exact oddu_tripartite_demand_cap G a L R S A hLR hLS hRS
      (hDis.symm.mono (hLM.trans hMB) Subset.rfl) (hDis.symm.mono (hRM.trans hMB) Subset.rfl)
      (hDis.symm.mono (hSM.trans hMB) Subset.rfl) (mem_filter.mp ha).2.1.le
  have h := oddu_incidence_budget P W (fun a p=>G.Adj a p.1 ∧ G.Adj a p.2) 3 hRows hCols
  have hWC : W.card=12 := oddu_demand_three_card hL hR hS hLR hRS
  rwa [hWC] at h

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33k_requires_blocker
    (G : SimpleGraph V) (B : Finset V) (hF : Fails G)
    (hSize : B.card + 2 = ((countSet G).card + 1) / 2)
    (hCleanB : ∀ v ∈ B, 3 ≤ ((cutNbrs G v) \ B).card)
    {x u : V} (hx : x ∉ B) (hu : u ∉ B) (hxu : x ≠ u)
    (hX : 2 ≤ ((cutNbrs G x) \ (B ∪ {x,u})).card)
    (hU : 2 ≤ ((cutNbrs G u) \ (B ∪ {x,u})).card) :
    ∃ b ∈ B, ((cutNbrs G b) \ B).card = 3 ∧ G.Adj b x ∧ G.Adj b u := by
  let R : Finset V := {x,u}
  by_contra hNo
  have hD : Disjoint B R := disjoint_left.mpr (by
    intro v hvB hvR
    simp only [R, mem_insert, mem_singleton] at hvR
    rcases hvR with rfl | rfl
    · exact hx hvB
    · exact hu hvB)
  have hRc : R.card = 2 := card_pair hxu
  apply hF
  refine ⟨B∪R, ?_, by rw [card_union_of_disjoint hD,hRc,hSize]⟩
  intro v hv
  have hKeep : 2 ≤ ((cutNbrs G v) \ (B∪R)).card := by
    rcases mem_union.mp hv with hvB | hvR
    · let N := cutNbrs G v \ B
      have hMin : 3 ≤ N.card := hCleanB v hvB
      have hSum := card_sdiff_add_card_inter N R
      have hLoss : (N∩R).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hRc
      have hR : (N∩R).card ≠ 2 ∨ N.card ≠ 3 := by
        by_contra! h
        have he : N∩R = R := eq_of_subset_of_card_le inter_subset_right (hRc.trans h.1.symm).le
        have h1 : x ∈ N∩R := by rw [he]; simp [R]
        have h2 : u ∈ N∩R := by rw [he]; simp [R]
        exact hNo ⟨v,hvB,h.2, mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h1).1).1,
          mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp h2).1).1⟩
      change 2 ≤ (cutNbrs G v \ (B ⊔ R)).card
      rw [← sdiff_sdiff]
      change 2 ≤ (N\R).card
      rcases hR with h | h <;> omega
    · simp only [R,mem_insert,mem_singleton] at hvR
      rcases hvR with rfl | rfl
      · exact hX
      · exact hU
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hKeep
  exact ⟨a,b,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2,hn,
    mem_cutNbrs.mp (mem_sdiff.mp ha).1, mem_cutNbrs.mp (mem_sdiff.mp hb).1⟩


theorem oddu_close_t33lo_both_clean_large_strong_vertices_le_five
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    let A := highSide G c q
    let B := highSide G c (!q)
    let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
    D.card ≤ 5 ∧
      (D.card = 5 → ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        (cutNbrs G b₂ ∩ B) = ∅ ∧ (cutNbrs G b₃ ∩ B) = ∅ ∧
        (cutNbrs G b₂).card = 3 ∧ (cutNbrs G b₃).card = 3 ∧
        triangleCount G b₂ = 2 ∧ triangleCount G b₃ = 3) := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
  change D.card≤5 ∧ (D.card=5 → _)
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  have hAvB {v : V} (hv : v ∈ A) : v ∉ B := fun hb => disjoint_left.mp hDis hv hb
  obtain ⟨l,x,y,hLow,hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh
      c hMax q hBig hCleanA hCleanB
  change 2 ≤ (cutNbrs G x∩A).card at hxBranch
  have hl : l∈lowTwo G := by simp [hLow]
  have hlHigh : l∉highVertices G := by
    intro h
    have := mem_lowTwo.mp hl
    have := mem_highVertices.mp h
    omega
  have hxl : G.Adj x l := (mem_cutNbrs.mp (by simp [hL] : x∈cutNbrs G l)).symm
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  let F := B.filter (fun b => G.Adj b x ∧ (cutNbrs G b∩B)=∅ ∧ (cutNbrs G b).card=3)
  have hFsmall {b : V} (hb : b∈F) : 2≤triangleCount G b ∧ triangleCount G b≤3 := by
    obtain ⟨hbB,_,_,hDeg⟩ := mem_filter.mp hb
    have hm := hMin b (highSide_mem.mp hbB).1
    have hUpper := card_le_card (show incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2
      from fun P hP => incidentPairImage_sub G b hP)
    rw [incidentPairImage_card,card_powersetCard,hDeg] at hUpper
    exact ⟨hm,hUpper.trans (by decide)⟩
  have hFInj : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb=>(highSide_mem.mp (mem_filter.mp hb).1).1)
  have hFS : F.image (triangleCount G) ⊆ Icc 2 3 := by
    intro n hn'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn'
    exact mem_Icc.mpr (hFsmall hb)
  have hFC : F.card≤2 := by
    have h := card_le_card hFS
    rwa [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide] at h
  have hBlock {u : V} (hu : u∈D.erase x) :
      ∃ b∈F, u∈(cutNbrs G b).erase x := by
    obtain ⟨hux,huD⟩ := mem_erase.mp hu
    obtain ⟨huA,huStrong⟩ := mem_filter.mp huD
    let X := (cutNbrs G x∩A).erase u
    have hX : X.Nonempty := by
      apply card_pos.mp
      rw [show X=(cutNbrs G x∩A).erase u from rfl]
      by_cases hm : u∈cutNbrs G x∩A
      · rw [card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        omega
    obtain ⟨r,hr⟩ := hX
    obtain ⟨hru,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr'
    have hlOut : l∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxl,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hlHigh (highSide_mem.mp he).1
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (fun hlx=>hlHigh (hlx ▸ (highSide_mem.mp hx).1))
          (fun hlu=>hlHigh (hlu ▸ (highSide_mem.mp huA).1))
    have hrOut : r∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨hrN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hrA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (mem_cutNbrs.mp hrN).ne.symm hru
    have hxOut : 2≤((cutNbrs G x)\(B∪{x,u})).card :=
      one_lt_card.mpr ⟨l,hlOut,r,hrOut,fun e=>hlHigh (e ▸ (highSide_mem.mp hrA).1)⟩
    have huOut : 2≤((cutNbrs G u)\(B∪{x,u})).card := by
      have hc' : 2≤((cutNbrs G u∩A).erase x).card := by
        by_cases h : x∈cutNbrs G u∩A
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      apply hc'.trans
      apply card_le_card
      intro v hv
      obtain ⟨hvx,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvN,hvA⟩ := mem_inter.mp hv'
      refine mem_sdiff.mpr ⟨hvN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hvA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim hvx (mem_cutNbrs.mp hvN).ne.symm
    obtain ⟨b,hb,hRow,hbx,hbu⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB huA) hux.symm hxOut huOut
    have hEmpty : cutNbrs G b∩B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
        hb (mem_inter.mp hv).2 hbx (mem_cutNbrs.mp (mem_inter.mp hv).1) (fun a ha _=>hCleanA a ha)
    have hDeg : (cutNbrs G b).card=3 := by
      have hs := card_sdiff_add_card_inter (cutNbrs G b) B
      rw [hEmpty,card_empty] at hs
      omega
    exact ⟨b,mem_filter.mpr ⟨hb,hbx,hEmpty,hDeg⟩,mem_erase.mpr ⟨hux,mem_cutNbrs.mpr hbu⟩⟩
  have hDC : (D.erase x).card≤F.card*2 := by
    have hS : D.erase x ⊆ F.biUnion (fun b => (cutNbrs G b).erase x) := by
      intro u hu
      exact mem_biUnion.mpr (hBlock hu)
    have hBound := (card_le_card hS).trans card_biUnion_le
    have hSum : (∑ b∈F,((cutNbrs G b).erase x).card)=F.card*2 := by
      calc
        _ = ∑ b∈F, 2 := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨_,hbx,_,hDeg⟩ := mem_filter.mp hb
          rw [card_erase_of_mem (mem_cutNbrs.mpr hbx),hDeg]
        _ = _ := by simp
    rwa [hSum] at hBound
  have hD : D.card≤(D.erase x).card+1 := by
    by_cases h : x∈D
    · rw [card_erase_of_mem h]; have := card_pos.mpr (show D.Nonempty from ⟨x,h⟩); omega
    · rw [erase_eq_of_notMem h]; omega
  refine ⟨by omega,?_⟩
  intro he
  have hFull : F.image (triangleCount G) = Icc 2 3 := by
    apply eq_of_subset_of_card_le hFS
    rw [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide]
    omega
  have h2 : 2∈F.image (triangleCount G) := by rw [hFull]; decide
  have h3 : 3∈F.image (triangleCount G) := by rw [hFull]; decide
  obtain ⟨b₂,hb₂,ht₂⟩ := mem_image.mp h2
  obtain ⟨b₃,hb₃,ht₃⟩ := mem_image.mp h3
  obtain ⟨hb₂B,_,he₂,hd₂⟩ := mem_filter.mp hb₂
  obtain ⟨hb₃B,_,he₃,hd₃⟩ := mem_filter.mp hb₃
  exact ⟨b₂,hb₂B,b₃,hb₃B,he₂,he₃,hd₂,hd₃,ht₂,ht₃⟩

#print axioms oddu_close_t33lo_both_clean_large_strong_vertices_le_five
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_blocker_support_degree_three
    (G : SimpleGraph V) (hF : Fails G) (ht : (countSet G).card = 33)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    {l x y b : V} (hl : l ∈ lowTwo G)
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c (!q))
    (hL : cutNbrs G l = {x,y}) (hb : b ∈ highSide G c (!q))
    (hbx : G.Adj b x) (hR : ((cutNbrs G b) \ highSide G c (!q)).card = 3) :
    (cutNbrs G b).card = 3 := by
  have hEmpty : cutNbrs G b ∩ highSide G c (!q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
        hb (mem_inter.mp hw).2 hbx (mem_cutNbrs.mp (mem_inter.mp hw).1) (fun a ha _=>hCleanA a ha)
  have hs := card_sdiff_add_card_inter (cutNbrs G b) (highSide G c (!q))
  rw [hEmpty,card_empty,hR] at hs
  omega

theorem oddu_close_t33lo_both_clean_split_support_misses_at_most_one_branching
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y : V} (hl : l ∈ lowTwo G)
    (hx : x ∈ highSide G c q) (hy : y ∈ highSide G c (!q))
    (hL : cutNbrs G l = {x,y}) (hxBranch : 2 ≤ (cutNbrs G x ∩ highSide G c q).card) :
    (by classical exact ((highSide G c q).filter (fun u => u≠x ∧ ¬G.Adj x u ∧
      2 ≤ (cutNbrs G u ∩ highSide G c q).card)).card ≤ 1) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAvB {v : V} (hv : v∈A) : v∉B := fun h=>disjoint_left.mp hDis hv h
  have hBC : B.card=15 := by
    have htAB := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at htAB
    change A.card=16 at hBig
    omega
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hBlock {u : V} (huA : u∈A) (hux : u≠x) (hxu : ¬G.Adj x u)
      (huBranch : 2≤(cutNbrs G u∩A).card) :
      ∃ b∈B, (cutNbrs G b).card=3 ∧ triangleCount G b=2 ∧ G.Adj b x ∧ G.Adj b u := by
    have hKeep {v w : V} (hnAdj : ¬G.Adj v w)
        (hvB : 2≤(cutNbrs G v∩A).card) :
        2≤(cutNbrs G v\(B∪{v,w})).card := by
      apply hvB.trans
      apply card_le_card
      intro r hr
      obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
      refine mem_sdiff.mpr ⟨hrN,?_⟩
      intro he
      rcases mem_union.mp he with he | he
      · exact hAvB hrA he
      · simp only [mem_insert,mem_singleton] at he
        rcases he with rfl | rfl
        · exact (mem_cutNbrs.mp hrN).ne rfl
        · exact hnAdj (mem_cutNbrs.mp hrN)
    obtain ⟨b,hb,hR,hbx,hbu⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB huA) hux.symm (hKeep hxu hxBranch)
      (by simpa [pair_comm] using hKeep (fun h=>hxu h.symm) huBranch)
    have hd := t33n_blocker_support_degree_three G hF ht c hMax q hBig hCleanA hl hx hy hL hb hbx hR
    have hUpper : triangleCount G b≤2 := by
      have hS := incidentPairImage_sub G b
      have hM : {x,u} ∈ (cutNbrs G b).powersetCard 2 := by
        apply mem_powersetCard.mpr
        exact ⟨insert_subset (mem_cutNbrs.mpr hbx) (singleton_subset_iff.mpr (mem_cutNbrs.mpr hbu)),card_pair hux.symm⟩
      have hAbsent := nonadj_pair_not_incidentImage G b x u hxu hux.symm
      have hSub : incidentPairImage G b ⊆ ((cutNbrs G b).powersetCard 2).erase {x,u} :=
        fun P hP=>mem_erase.mpr ⟨fun e=>hAbsent (e ▸ hP),hS hP⟩
      have hC := card_le_card hSub
      rw [incidentPairImage_card,card_erase_of_mem hM,card_powersetCard,hd] at hC
      exact hC
    exact ⟨b,hb,hd,by have := hMin b (highSide_mem.mp hb).1; omega,hbx,hbu⟩
  apply card_le_one.mpr
  intro u hu v hv
  by_contra hne
  obtain ⟨huA,hux,hxu,huE⟩ := mem_filter.mp hu
  obtain ⟨hvA,hvx,hxv,hvE⟩ := mem_filter.mp hv
  obtain ⟨b,hb,hbd,hbt,hbx,hbu⟩ := hBlock huA hux hxu huE
  obtain ⟨b',hb',_,hbt',_,hbv⟩ := hBlock hvA hvx hxv hvE
  have he := hInj (highSide_mem.mp hb).1 (highSide_mem.mp hb').1 (hbt.trans hbt'.symm)
  subst b'
  have hNear : (cutNbrs G b).card.choose 2 ≤ triangleCount G b+1 := by rw [hbd,hbt]; decide
  have hPair := nearCap_unique_missing_pair G b hNear (mem_cutNbrs.mpr hbx) (mem_cutNbrs.mpr hbu)
    (mem_cutNbrs.mpr hbx) (mem_cutNbrs.mpr hbv) hux.symm hvx.symm hxu hxv
  have huv : u∈({x,v}:Finset V) := hPair ▸ (mem_insert_of_mem (mem_singleton_self u))
  simp only [mem_insert,mem_singleton] at huv
  exact huv.elim hux hne

#print axioms oddu_close_t33lo_both_clean_split_support_misses_at_most_one_branching
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_union_pairwise_intersections
    {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (S : Finset ι) (W : ι → Finset X)
    (h : ∀ i∈S, ∀ j∈S, i≠j → (W i ∩ W j).card ≤ 1) :
    (∑ i∈S,(W i).card) ≤ (S.biUnion W).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ a∈S, ∀ b∈S, a≠b → (W a ∩ W b).card≤1 :=
      fun a ha b hb hab=> h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    have hInner : W i ∩ S.biUnion W ⊆ S.biUnion (fun j => W i ∩ W j) := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx2
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx1,hxj⟩⟩
    have hI := (card_le_card hInner).trans card_biUnion_le
    have hh := sum_le_sum (fun j hj=>h i (mem_insert_self i S) j
      (mem_insert_of_mem hj) (fun e=>hi (e.symm ▸ hj)))
    have hI' : (W i ∩ S.biUnion W).card≤S.card := by
      simpa using hI.trans hh
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi,Nat.choose_succ_succ,Nat.choose_one_right]
    change (W i).card + ∑ b∈S,(W b).card ≤ (W i ∪ S.biUnion W).card + (S.card + S.card.choose 2)
    have he := card_union_add_card_inter (W i) (S.biUnion W)
    have ht := ih hS
    omega

private theorem t33n_missing_lower (G : SimpleGraph V)
    (E C : Finset V) (hC : C⊆E) {m : ℕ}
    (h : ∀ v∈C, m ≤ ((E\cutNbrs G v).erase v).card) :
    let N : Finset (Finset V) := (by classical exact (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V)))
    m*C.card ≤ N.card + C.card.choose 2 := by
  classical
  dsimp only
  let N := (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V))
  let Q : V → Finset (Finset V) := fun v=>((E\cutNbrs G v).erase v).image (fun u=>{v,u})
  have hQCard (x : V) (hx : x∈C) : m ≤ (Q x).card := by
    apply (h x hx).trans_eq
    symm
    apply card_image_of_injOn
    intro u hu r _ hEq
    change ({x,u} : Finset V) = {x,r} at hEq
    have he : u ∈ ({x,r} : Finset V) := by rw [←hEq]; simp
    rcases mem_insert.mp he with h|h
    · exact ((mem_erase.mp hu).1 h).elim
    · exact mem_singleton.mp h
  have hQSub (x : V) (hx : x∈C) : Q x⊆N := by
    intro T hT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hT
    obtain ⟨hux,huS⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp huS
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (hC hx) (singleton_subset_iff.mpr huE),card_pair hux.symm⟩,?_⟩
    intro h
    exact huN (mem_cutNbrs.mpr (h (mem_insert_self x {u})
      (mem_insert_of_mem (mem_singleton_self u)) hux.symm))
  have hInt (v w : V) (hvw : v≠w) : (Q v∩Q w).card≤1 := by
    apply (card_le_card (t := {{v,w}}) ?_).trans_eq (card_singleton _)
    intro T hT
    obtain ⟨hTv,hTw⟩ := mem_inter.mp hT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hTv
    obtain ⟨r,hr,hEq⟩ := mem_image.mp hTw
    have hWM : w ∈ ({v,u} : Finset V) := by rw [←hEq]; simp
    rcases mem_insert.mp hWM with he | he
    · exact (hvw he.symm).elim
    · simp [mem_singleton.mp he]
  have hU : C.biUnion Q ⊆ N := by
    intro T hT
    obtain ⟨v,hv,hTv⟩ := mem_biUnion.mp hT
    exact hQSub v hv hTv
  have hSum := t33n_union_pairwise_intersections C Q (fun v _ w _ hvw => hInt v w hvw)
  have hLo := sum_le_sum (fun v hv=>hQCard v hv)
  simp only [sum_const,smul_eq_mul] at hLo
  rw [mul_comm] at hLo
  exact (hLo.trans hSum).trans (Nat.add_le_add_right (card_le_card hU) _)

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_nonedge_caps (G : SimpleGraph V) (A B E : Finset V)
    (hF : Fails G) (hSize : B.card+2=((countSet G).card+1)/2)
    (hDis : Disjoint A B) (hES : E⊆A)
    (hEA : ∀ v∈E, 2≤(cutNbrs G v∩A).card)
    (hCleanB : ∀ v∈B, 3≤((cutNbrs G v)\B).card)
    (hBMatching : ∀ v∈B, (cutNbrs G v∩B).card≤1)
    (hMin : ∀ v∈B, 2≤triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (↑B : Set V)) :
    (by classical
      let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
      let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
      exact (N.card≤1 ∨ ∃ b∈F, 0<(cutNbrs G b∩B).card ∧ triangleCount G b≤6) ∧ N.card≤9 ∧
        ((∀ b∈F, triangleCount G b≤3 → (cutNbrs G b).card=3) → N.card≤4)) := by
  classical
  dsimp only
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  change (N.card≤1 ∨ ∃ b∈F, 0<(cutNbrs G b∩B).card ∧ triangleCount G b≤6) ∧ N.card≤9 ∧ ((∀ b∈F, triangleCount G b≤3 → (cutNbrs G b).card=3) → N.card≤4)
  let R : V → Finset (Finset V) := fun b=>((cutNbrs G b)\B).powersetCard 2
  let W : V → Finset (Finset V) := fun b=>(R b).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  have hAvB {v : V} (h : v∈A) : v∉B:=fun hb=>disjoint_left.mp hDis h hb
  have hKeep {v w : V} (hv : v∈E) (hvw : ¬G.Adj v w) :
      2≤(cutNbrs G v\(B∪{v,w})).card := by
    apply (hEA v hv).trans
    apply card_le_card
    intro r hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr
    refine mem_sdiff.mpr ⟨hrN,?_⟩
    intro he
    rcases mem_union.mp he with he | he
    · exact hAvB hrA he
    · simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl
      · exact (mem_cutNbrs.mp hrN).ne rfl
      · exact hvw (mem_cutNbrs.mp hrN)
  have hNSub : N ⊆ F.biUnion W := by
    intro T hT
    obtain ⟨hCard,hNC⟩ := mem_filter.mp hT
    obtain ⟨hTS,hTC⟩ := mem_powersetCard.mp hCard
    obtain ⟨x,u,hxu,rfl⟩ := card_eq_two.mp hTC
    have hx : x∈E := hTS (mem_insert_self x {u})
    have hu : u∈E := hTS (mem_insert_of_mem (mem_singleton_self u))
    have hNo : ¬G.Adj x u := by
      intro h
      have hp : ({x,u} : Finset V)∈adjacentPairFamily G E := (odd_mem_edgePairs G E _).mpr
        ⟨x,u,hx,hu,h,rfl⟩
      exact hNC (mem_filter.mp hp).2
    obtain ⟨b,hb,hRb,hbx,hbu⟩ := t33k_requires_blocker G B hF hSize hCleanB
      (hAvB (hES hx)) (hAvB (hES hu)) hxu (hKeep hx hNo)
      (by simpa only [pair_comm] using hKeep hu (fun he => hNo he.symm))
    have hxN := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbx,hAvB (hES hx)⟩
    have huN := mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbu,hAvB (hES hu)⟩
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,hRb⟩,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset hxN (singleton_subset_iff.mpr huN),card_pair hxu⟩,hNC⟩⟩
  have hW3 {b : V} (hb : b∈F) : (W b).card≤3 := by
    apply (card_le_card (filter_subset _ _)).trans
    change (R b).card≤3
    rw [show (R b).card=((cutNbrs G b)\B).card.choose 2 from card_powersetCard _ _,
      (mem_filter.mp hb).2]
    decide
  have hWDeg {b : V} (hb : b∈F) : (cutNbrs G b).card≤4 := by
    have x := card_sdiff_add_card_inter (cutNbrs G b) B
    have y := hBMatching b (mem_filter.mp hb).1
    have z := (mem_filter.mp hb).2
    omega
  have hWFull (b : V) : (W b).card + triangleCount G b≤(cutNbrs G b).card.choose 2 := by
    have hDisW : Disjoint (W b) (incidentPairImage G b) :=
      disjoint_left.mpr (fun _ hn hi=>(mem_filter.mp hn).2
        (fun _ hx _ hy hne => incidentPair_clique G b hi hx hy hne))
    have hS : W b ∪ incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2 := by
      intro T hT
      rcases mem_union.mp hT with hW | hI
      · obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
        exact mem_powersetCard.mpr ⟨hSub.trans sdiff_subset,hCard⟩
      · exact incidentPairImage_sub G b hI
    have hC := card_le_card hS
    rwa [card_union_of_disjoint hDisW,incidentPairImage_card,card_powersetCard] at hC
  have hW6 {b : V} (hb : b∈F) : (W b).card+triangleCount G b≤6 :=
    (hWFull b).trans ((Nat.choose_le_choose 2 (hWDeg hb)).trans (by decide))
  have hRange : F.image (triangleCount G) ⊆ Icc 2 6 := by
    intro k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have h := hW6 hb
    exact mem_Icc.mpr ⟨hMin b (mem_filter.mp hb).1,by omega⟩
  have hInjF : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb => (mem_filter.mp hb).1)
  have hSum (C : ℕ → ℕ) (hC : ∀ b∈F, (W b).card≤C (triangleCount G b)) :
      N.card≤∑ k∈Icc 2 6,C k := by
    calc
      N.card ≤ (F.biUnion W).card := card_le_card hNSub
      _ ≤ ∑ b∈F,(W b).card := card_biUnion_le
      _ ≤ ∑ b∈F,C (triangleCount G b) := sum_le_sum hC
      _ = ∑ k∈F.image (triangleCount G),C k := (sum_image hInjF).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _=>Nat.zero_le _)
  refine ⟨?_,?_,?_⟩
  · by_cases h : ∃ b∈F, 0<(cutNbrs G b∩B).card ∧ triangleCount G b≤6
    · exact Or.inr h
    · apply Or.inl
      have hC (b : V) (hb : b∈F) : (W b).card≤3-triangleCount G b := by
        have hBig := hW6 hb
        have hSmall : (cutNbrs G b∩B).card=0 := by
          by_contra hh
          exact h ⟨b,hb,by omega,by omega⟩
        have hPart := card_sdiff_add_card_inter (cutNbrs G b) B
        have hRow := (mem_filter.mp hb).2
        have hDeg : (cutNbrs G b).card=3 := by omega
        have hLocal := hWFull b
        rw [hDeg,show (3:ℕ).choose 2=3 by decide] at hLocal
        omega
      exact (hSum (fun k=>3-k) hC).trans (by decide)
  · apply (hSum (fun k=>min 3 (6-k)) (fun b hb=>le_min (hW3 hb) (by have := hW6 hb; omega))).trans
    decide
  · intro hReserve
    have hbnd (b : V) (hb : b∈F) : (W b).card ≤
        (if triangleCount G b≤3 then 3-triangleCount G b else min 3 (6-triangleCount G b)) := by
      by_cases h : triangleCount G b≤3
      · rw [if_pos h]
        have hh := hWFull b
        rw [hReserve b hb h] at hh
        have hn : (3:ℕ).choose 2=3 := by decide
        omega
      · rw [if_neg h]
        exact le_min (hW3 hb) (by have := hW6 hb; omega)
    exact (hSum (fun k=>if k≤3 then 3-k else min 3 (6-k)) hbnd).trans (by decide)

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem t33n_strong_support_consumes_ranks
    (G : SimpleGraph V) (hF : Fails G) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card)
    {l x y : V} (hl : l∈lowTwo G) (hx : x∈highSide G c q) (hy : y∈highSide G c (!q))
    (hL : cutNbrs G l={x,y}) (hxBranch : 2≤(cutNbrs G x∩highSide G c q).card)
    (he : 3 ≤ (((highSide G c q).filter (fun v => 3 ≤ (cutNbrs G v∩highSide G c q).card)).erase x).card) :
    (∀ b ∈ highSide G c (!q), triangleCount G b≤3 → (cutNbrs G b).card=3) ∧
      (let D := (highSide G c q).filter (fun v=>3≤(cutNbrs G v∩highSide G c q).card)
       (D.erase x).card=4 → x∈D → ∃ b∈highSide G c (!q), (cutNbrs G b).card=3 ∧
         triangleCount G b=2 ∧ cutNbrs G b⊆D) := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  change 2≤(cutNbrs G x∩A).card at hxBranch
  let D := A.filter (fun v => 3 ≤ (cutNbrs G v ∩ A).card)
  change 3≤(D.erase x).card at he
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hB : B.card = 15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  have hAvB {v : V} (hv : v ∈ A) : v ∉ B := fun hb => disjoint_left.mp hDis hv hb
  have hlHigh : l∉highVertices G := by
    intro h
    have := mem_lowTwo.mp hl
    have := mem_highVertices.mp h
    omega
  have hxl : G.Adj x l := (mem_cutNbrs.mp (by simp [hL] : x∈cutNbrs G l)).symm
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  let F := B.filter (fun b => G.Adj b x ∧ (cutNbrs G b∩B)=∅ ∧ (cutNbrs G b).card=3)
  have hFsmall {b : V} (hb : b∈F) : 2≤triangleCount G b ∧ triangleCount G b≤3 := by
    obtain ⟨hbB,_,_,hDeg⟩ := mem_filter.mp hb
    have hm := hMin b (highSide_mem.mp hbB).1
    have hUpper := card_le_card (show incidentPairImage G b ⊆ (cutNbrs G b).powersetCard 2
      from fun P hP => incidentPairImage_sub G b hP)
    rw [incidentPairImage_card,card_powersetCard,hDeg] at hUpper
    exact ⟨hm,hUpper.trans (by decide)⟩
  have hFInj : Set.InjOn (triangleCount G) (↑F : Set V) :=
    hInj.mono (fun b hb=>(highSide_mem.mp (mem_filter.mp hb).1).1)
  have hFS : F.image (triangleCount G) ⊆ Icc 2 3 := by
    intro n hn'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn'
    exact mem_Icc.mpr (hFsmall hb)
  have hFC : F.card≤2 := by
    have h := card_le_card hFS
    rwa [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide] at h
  have hBlock {u : V} (hu : u∈D.erase x) :
      ∃ b∈F, u∈(cutNbrs G b).erase x := by
    obtain ⟨hux,huD⟩ := mem_erase.mp hu
    obtain ⟨huA,huStrong⟩ := mem_filter.mp huD
    let X := (cutNbrs G x∩A).erase u
    have hX : X.Nonempty := by
      apply card_pos.mp
      rw [show X=(cutNbrs G x∩A).erase u from rfl]
      by_cases hm : u∈cutNbrs G x∩A
      · rw [card_erase_of_mem hm]
        omega
      · rw [erase_eq_of_notMem hm]
        omega
    obtain ⟨r,hr⟩ := hX
    obtain ⟨hru,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrN,hrA⟩ := mem_inter.mp hr'
    have hlOut : l∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨mem_cutNbrs.mpr hxl,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hlHigh (highSide_mem.mp he).1
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (fun hlx=>hlHigh (hlx ▸ (highSide_mem.mp hx).1))
          (fun hlu=>hlHigh (hlu ▸ (highSide_mem.mp huA).1))
    have hrOut : r∈(cutNbrs G x)\(B∪{x,u}) := by
      refine mem_sdiff.mpr ⟨hrN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hrA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim (mem_cutNbrs.mp hrN).ne.symm hru
    have hxOut : 2≤((cutNbrs G x)\(B∪{x,u})).card :=
      one_lt_card.mpr ⟨l,hlOut,r,hrOut,fun e=>hlHigh (e ▸ (highSide_mem.mp hrA).1)⟩
    have huOut : 2≤((cutNbrs G u)\(B∪{x,u})).card := by
      have hc' : 2≤((cutNbrs G u∩A).erase x).card := by
        by_cases h : x∈cutNbrs G u∩A
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      apply hc'.trans
      apply card_le_card
      intro v hv
      obtain ⟨hvx,hv'⟩ := mem_erase.mp hv
      obtain ⟨hvN,hvA⟩ := mem_inter.mp hv'
      refine mem_sdiff.mpr ⟨hvN,?_⟩
      intro he
      rcases mem_union.mp he with he|he
      · exact hAvB hvA he
      · simp only [mem_insert,mem_singleton] at he
        exact he.elim hvx (mem_cutNbrs.mp hvN).ne.symm
    obtain ⟨b,hb,hRow,hbx,hbu⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB hx) (hAvB huA) hux.symm hxOut huOut
    have hEmpty : cutNbrs G b∩B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
        hb (mem_inter.mp hv).2 hbx (mem_cutNbrs.mp (mem_inter.mp hv).1) (fun a ha _=>hCleanA a ha)
    have hDeg : (cutNbrs G b).card=3 := by
      have hs := card_sdiff_add_card_inter (cutNbrs G b) B
      rw [hEmpty,card_empty] at hs
      omega
    exact ⟨b,mem_filter.mpr ⟨hb,hbx,hEmpty,hDeg⟩,mem_erase.mpr ⟨hux,mem_cutNbrs.mpr hbu⟩⟩
  let W := F.biUnion (fun b => (cutNbrs G b).erase x)
  have hS : D.erase x⊆W := fun _ hu=>mem_biUnion.mpr (hBlock hu)
  have hW : W.card≤F.card*2 := by
    have hBound : W.card≤∑ b∈F,((cutNbrs G b).erase x).card := card_biUnion_le
    have hSum : (∑ b∈F,((cutNbrs G b).erase x).card)=F.card*2 := by
      calc
        _ = ∑ b∈F, 2 := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨_,hbx,_,hDeg⟩ := mem_filter.mp hb
          rw [card_erase_of_mem (mem_cutNbrs.mpr hbx),hDeg]
        _ = _ := by simp
    rwa [hSum] at hBound
  have hDC := (card_le_card hS).trans hW
  have hFull : F.image (triangleCount G) = Icc 2 3 := by
    apply eq_of_subset_of_card_le hFS
    rw [card_image_of_injOn hFInj,show (Icc 2 3 : Finset ℕ).card=2 by decide]
    omega
  constructor
  · intro b hb htB
    have hp : triangleCount G b∈Icc 2 3 := mem_Icc.mpr ⟨hMin b (highSide_mem.mp hb).1,htB⟩
    rw [←hFull] at hp
    obtain ⟨w,hw,hEq⟩ := mem_image.mp hp
    have hwB := (mem_filter.mp hw).1
    have heq := hInj (highSide_mem.mp hwB).1 (highSide_mem.mp hb).1 hEq
    exact heq ▸ (mem_filter.mp hw).2.2.2
  · change (D.erase x).card=4 → x∈D → _
    intro hDE hxD
    have hWeq : D.erase x=W := eq_of_subset_of_card_le hS (by omega)
    have hp : 2∈F.image (triangleCount G) := by rw [hFull]; decide
    obtain ⟨w,hw,hEq⟩ := mem_image.mp hp
    refine ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2.2.2,hEq,?_⟩
    intro r hr
    by_cases hrx : r=x
    · exact hrx.symm ▸ hxD
    · have hrW : r∈W := mem_biUnion.mpr ⟨w,hw,mem_erase.mpr ⟨hrx,hr⟩⟩
      exact mem_of_mem_erase (hWeq ▸ hrW)

end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem oddu_close_t33lo_both_clean_large_branching_card_and_missing_pairs
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (ht : (countSet G).card = 33)
    (hh : (highVertices G).card = 31)
    (c : V → Bool) (hMax : ∀ d, cutScore G d ≤ cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card = 16)
    (hCleanA : ∀ a ∈ highSide G c q, 3 ≤ ((cutNbrs G a) \ highSide G c q).card)
    (hCleanB : ∀ b ∈ highSide G c (!q), 3 ≤ ((cutNbrs G b) \ highSide G c (!q)).card) :
    (by classical
      let A := highSide G c q
      let E := A.filter (fun a => 2≤(cutNbrs G a∩A).card)
      let D := A.filter (fun a => 3≤(cutNbrs G a∩A).card)
      let N := (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V))
      exact E.card≤6 ∧ (E.card=6 → 4≤N.card) ∧ (E.card=6 → D.card≠4) ∧
        (E.card=6 → D.card≤3 → 6≤N.card) ∧ (E.card=5 → N.card≤1 → D.card=5) ∧
        (E.card=5 → 1≤N.card)) := by
  classical
  dsimp only
  let A := highSide G c q
  let B := highSide G c (!q)
  let E := A.filter (fun a => 2≤(cutNbrs G a∩A).card)
  let D := A.filter (fun a => 3≤(cutNbrs G a∩A).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V) => ¬G.IsClique (↑T : Set V))
  change E.card≤6 ∧ (E.card=6 → 4≤N.card) ∧ (E.card=6 → D.card≠4) ∧
    (E.card=6 → D.card≤3 → 6≤N.card) ∧ (E.card=5 → N.card≤1 → D.card=5) ∧
    (E.card=5 → 1≤N.card)
  obtain ⟨l,x,y,hLow,hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh
      c hMax q hBig hCleanA hCleanB
  have hl : l∈lowTwo G := by simp [hLow]
  change 2≤(cutNbrs G x∩A).card at hxBranch
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hB : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    change A.card=16 at hBig
    omega
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hBound := t33n_nonedge_caps G A B E hF (by omega) hDis (filter_subset _ _)
    (fun _ hv=>(mem_filter.mp hv).2) hCleanB
    (fun b hb=>t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb)
    (fun b hb=>hMin b (highSide_mem.mp hb).1)
    (hInj.mono (fun _ hb=>(highSide_mem.mp hb).1))
  have hBound := hBound.2
  change N.card≤9 ∧ _ at hBound
  have hSub : D⊆E := by
    intro v hv
    obtain ⟨hvA,hvD⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvA,by omega⟩
  have hSD := card_sdiff_add_card_eq_card hSub
  have hD := (oddu_close_t33lo_both_clean_large_strong_vertices_le_five G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).1
  change D.card≤5 at hD
  have hMissX : ((E\cutNbrs G x).erase x).card≤1 := by
    have hp := oddu_close_t33lo_both_clean_split_support_misses_at_most_one_branching
      G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB hl hx hy hL hxBranch
    apply (card_le_card (t := A.filter (fun u=>u≠x ∧ ¬G.Adj x u ∧
      2≤(cutNbrs G u∩A).card)) ?_).trans hp
    intro u hu
    obtain ⟨hux,huR⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp huR
    exact mem_filter.mpr ⟨(mem_filter.mp huE).1,hux,
      fun ha=>huN (mem_cutNbrs.mpr ha),(mem_filter.mp huE).2⟩
  have hMissingDegree {v : V} (hv : v∈E) :
      E.card ≤ ((E\cutNbrs G v).erase v).card+1+(cutNbrs G v∩A).card := by
    have hOut : v∈E\cutNbrs G v := mem_sdiff.mpr ⟨hv,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have hs := card_sdiff_add_card_inter E (cutNbrs G v)
    have he := card_erase_of_mem hOut
    have hi : (E∩cutNbrs G v).card≤(cutNbrs G v∩A).card := by
      apply card_le_card
      intro w hw
      exact mem_inter.mpr ⟨(mem_inter.mp hw).2,filter_subset _ _ (mem_inter.mp hw).1⟩
    omega
  have hMissing (j m : ℕ) (hj : j≤(E\D).card) (hm : m+3≤E.card) :
      m*j≤N.card+j.choose 2 := by
    obtain ⟨C,hC,hCj⟩ := exists_subset_card_eq hj
    have hCE : C⊆E := hC.trans sdiff_subset
    have he := t33n_missing_lower G E C hCE (m := m) (fun v hv=>by
      obtain ⟨hvE,hvD⟩ := mem_sdiff.mp (hC hv)
      have hd : (cutNbrs G v∩A).card≤2 := by
        by_contra! he
        exact hvD (mem_filter.mpr ⟨filter_subset _ _ hvE,he⟩)
      have ht := hMissingDegree hvE
      omega)
    change m*C.card≤N.card+C.card.choose 2 at he
    simpa only [hCj] using he
  have hReserve (he : 6≤E.card) (hd : 4≤D.card) : N.card≤4 := by
    have hxD : x∈D := mem_filter.mpr ⟨hx,by have := hMissingDegree hxE; omega⟩
    have hT := t33n_strong_support_consumes_ranks G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
      hl hx hy hL hxBranch (by change 3≤(D.erase x).card; rw [card_erase_of_mem hxD]; omega)
    exact hBound.2 (fun b hb htB=>hT.1 b (mem_filter.mp hb).1 htB)
  have hSix : E.card≤6 := by
    by_contra! he
    by_cases hd : D.card≤3
    · have hm := hMissing 4 4 (by omega) (by omega)
      have hC : (4:ℕ).choose 2=6 := by decide
      omega
    · have hR := hReserve (by omega) (by omega)
      have hm := hMissing 2 4 (by omega) (by omega)
      have hC : (2:ℕ).choose 2=1 := by decide
      omega
  have hD5 (he : E.card=5) (hn : N.card≤1) : D.card=5 := by
    by_contra hNot
    have hMiss := hMissing 1 2 (by omega) (by omega)
    have hC : (1:ℕ).choose 2=0 := by decide
    omega
  refine ⟨hSix,fun he=>?_,fun he hd=>?_,fun he hd=>?_,hD5,fun he=>?_⟩
  · by_cases hd : D.card≤4
    · have hm₂ := hMissing 2 3 (by omega) (by omega)
      have hC : (2:ℕ).choose 2=1 := by decide
      omega
    · have hxD : x∈D := mem_filter.mpr ⟨hx,by have := hMissingDegree hxE; omega⟩
