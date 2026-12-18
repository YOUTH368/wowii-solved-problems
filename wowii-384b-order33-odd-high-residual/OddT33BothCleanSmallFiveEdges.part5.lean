
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem t33n_linked_same_row_edges_rank (G : SimpleGraph V) (B : Finset V)
    {a b : V} (ha : a∈B) (hb : b∈B) (hab : G.Adj a b)
    (hA : (cutNbrs G a∩B).card≤1) (hB : (cutNbrs G b∩B).card≤1)
    (hCount : (adjacentPairFamily G (cutNbrs G a\B)).card=
      (adjacentPairFamily G (cutNbrs G b\B)).card) :
    triangleCount G a=triangleCount G b := by
  classical
  let U := cutNbrs G a\B
  let W := cutNbrs G b\B
  have hAs : cutNbrs G a∩B={b} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_cutNbrs.mpr hab,hb⟩)) (by simpa)
  have hBs : cutNbrs G b∩B={a} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_cutNbrs.mpr hab.symm,ha⟩)) (by simpa)
  have hUa : U∪{b}=cutNbrs G a := by rw [←hAs]; exact sdiff_union_inter _ _
  have hWb : W∪{a}=cutNbrs G b := by rw [←hBs]; exact sdiff_union_inter _ _
  have hDU : Disjoint ({b}:Finset V) U := disjoint_singleton_left.mpr
    (fun h=>(mem_sdiff.mp h).2 hb)
  have hDW : Disjoint ({a}:Finset V) W := disjoint_singleton_left.mpr
    (fun h=>(mem_sdiff.mp h).2 ha)
  have hT (v : V) : (oddEdgePairs G ({v}:Finset V)).card=0 := by
    have h := odd_edgePairs_card_le_choose G ({v}:Finset V)
    simpa using h
  rw [odd_triangleCount_eq_edgePairs,odd_triangleCount_eq_edgePairs,←hUa,←hWb,
    union_comm U,union_comm W,odd_edgePairs_card_union G {b} U hDU,
    odd_edgePairs_card_union G {a} W hDW,hT b,hT a,sum_singleton,sum_singleton]
  have h1 : cutNbrs G b∩U=W∩U := by
    ext x
    simp only [U,W,mem_inter,mem_sdiff]
    tauto
  have h2 : cutNbrs G a∩W=U∩W := by
    ext x
    simp only [U,W,mem_inter,mem_sdiff]
    tauto
  change (oddEdgePairs G U).card=(oddEdgePairs G W).card at hCount
  rw [hCount,h1,h2,inter_comm W U]

omit [Fintype V] in
private theorem t33n_three_row_edges_with_unique_missing (G : SimpleGraph V) (E S : Finset V)
    (T : Finset V) (hS : S⊆E) (hCard : S.card=3)
    (hUnique : (by classical exact ((E.powersetCard 2).filter (fun (P : Finset V)=>¬G.IsClique (↑P : Set V))))={T}) :
    (adjacentPairFamily G S).card + (if T⊆S then 1 else 0)=3 := by
  classical
  let R := (S.powersetCard 2).filter (fun (P : Finset V)=>¬G.IsClique (↑P : Set V))
  have hParts : (adjacentPairFamily G S).card+R.card=3 := by
    have h := (card_filter_add_card_filter_not (fun (P : Finset V)=>G.IsClique (↑P : Set V))
      (s:=S.powersetCard 2)).trans (card_powersetCard 2 S)
    change (adjacentPairFamily G S).card+R.card=S.card.choose 2 at h
    rw [hCard,show (3:ℕ).choose 2=3 by decide] at h
    exact h
  have hR : R⊆({T}:Finset (Finset V)) := by
    intro P hp
    obtain ⟨hP,hPC⟩ := mem_filter.mp hp
    obtain ⟨hPS,hP2⟩ := mem_powersetCard.mp hP
    rw [←hUnique]
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hPS.trans hS,hP2⟩,hPC⟩
  by_cases hTS : T⊆S
  · have hT : T∈R := by
      have h : T∈(E.powersetCard 2).filter (fun (P : Finset V)=>¬G.IsClique (↑P : Set V)) := by
        rw [hUnique]; simp
      obtain ⟨hP,hNC⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTS,(mem_powersetCard.mp hP).2⟩,hNC⟩
    have hEq : R={T} := subset_antisymm hR (singleton_subset_iff.mpr hT)
    simpa [hEq,hTS] using hParts
  · have hEmpty : R=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro P h
      have he := mem_singleton.mp (hR h)
      exact hTS (he ▸ (mem_powersetCard.mp (mem_filter.mp h).1).1))
    simpa [hEmpty,hTS] using hParts

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem t33lo_both_clean_four_edges_cannot_have_five_branch
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card)
    (hK : (adjacentPairFamily G (highSide G c (!q))).card=4)
    (heFive : ((highSide G c q).filter (fun v=>2≤(cutNbrs G v∩highSide G c q).card)).card=5) :
    False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  let D := A.filter (fun a=>3≤(cutNbrs G a∩A).card)
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let K := adjacentPairFamily G B
  let J := adjacentPairFamily G A
  let R := B.filter (fun b=>0<(cutNbrs G b∩B).card)
  let N := (E.powersetCard 2).filter (fun (T : Finset V)=>¬G.IsClique (↑T : Set V))
  change K.card=4 at hK
  change E.card=5 at heFive
  have hDis : Disjoint A B := highSides_disjoint G c q
  have hAB : A∪B=H := highSides_union G c q
  have hBA : B∪A=H := by rw [union_comm,hAB]
  have hAC : A.card=16 := hBig
  have hBC : B.card=15 := by
    have hSum := highSide_card_add G c q
    change A.card+B.card=(highVertices G).card at hSum
    omega
  have hES : E⊆A := filter_subset _ _
  have hBM (b : V) (hb : b∈B) : (cutNbrs G b∩B).card≤1 :=
    t33lo_clean_large_implies_small_matching G hF ht c hMax q hBig hCleanA hb
  obtain ⟨hZero,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨z,w,hZ,_,hAll,hCover0⟩ := t33lo_canonical_zero_partition G hShape hZero
  obtain ⟨l,hl0⟩ := card_eq_one.mp (show (lowTwo G).card=1 by omega)
  have hl : l∈lowTwo G := by simp [hl0]
  have hCover (a : V) : a∈H ∨ a=l ∨ a=z := by
    rcases hCover0 a with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [hl0] using h))
    · exact Or.inr (Or.inr h)
  have hLow (v : V) : (∑ a ∈ (cutNbrs G v \ H), ((cutNbrs G a).card-1))≤1 :=
    t33lo_triangle_low_sum_bound G H hl hZ hCover v 1 (fun _=>le_rfl)
  have hEraw := t33lo_both_clean_large_branching_card_and_missing_pairs
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hN1 : 1≤N.card := hEraw.2.2.2.2.2 heFive
  have hNle : N.card≤1 :=
    (t33lo_both_clean_four_edges_forces_branching_five_and_near_complete G hF hc hShape hn ht hh
      c hMax q hBig hCleanA hCleanB hK).2 heFive
  have hdFive : D.card=5 := hEraw.2.2.2.2.1 heFive hNle
  have hAE {a : V} (ha : a∈A) (he : a∉E) : (cutNbrs G a∩A).card≤1 := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨ha,hh⟩)
  have hEParts : (adjacentPairFamily G E).card+N.card=E.card.choose 2 := by
    exact (card_filter_add_card_filter_not _).trans (card_powersetCard _ _)
  have hJ : J.card≤20 := by
    have hCh := adjacentPairFamily_card_le_charged_edges G A E (A\E)
      (fun _ ha hn=>hAE ha hn) (fun _ ha hn _=>mem_sdiff.mpr ⟨ha,hn⟩)
    have hDif := card_sdiff_add_card_eq_card hES
    change J.card≤(A\E).card+(adjacentPairFamily G E).card at hCh
    rw [heFive,show (5:ℕ).choose 2=10 by decide] at hEParts
    omega
  have hTA {a : V} (ha : a∈A\E) : triangleCount G a≤20 := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have hBound := t33lo_triangle_local_bound G A B a ha 15 (hAE ha he) <|
      fun a' _ _=> (card_le_card (inter_subset_right :
        ((cutNbrs G a∩cutNbrs G a')∩B)⊆B)).trans_eq hBC
    rw [hAB] at hBound
    have hh := hLow a
    change triangleCount G a≤K.card+15+_ at hBound
    omega
  have hTB {b : V} (hb : b∈B\R) : triangleCount G b≤J.card+1 := by
    obtain ⟨hb,hr⟩ := mem_sdiff.mp hb
    have hEmpty : (cutNbrs G b∩B).card=0 := by
      by_contra hh
      exact hr (mem_filter.mpr ⟨hb,by omega⟩)
    have hBound := t33lo_triangle_local_bound G B A b hb 0 (hBM b hb) <|
      fun b' hb' hadj=> False.elim
        ((by rw [hEmpty]; decide : ¬0<(cutNbrs G b∩B).card)
          (card_pos.mpr ⟨b',mem_inter.mpr ⟨mem_cutNbrs.mpr hadj,hb'⟩⟩))
    rw [hBA] at hBound
    have hh := hLow b
    change triangleCount G b≤J.card+0+_ at hBound
    omega
  have hRC : R.card≤2*K.card := by
    have hRsub : R⊆K.biUnion id := by
      intro b hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨d,hd⟩ := card_pos.mp hb'
      obtain ⟨hdN,hdB⟩ := mem_inter.mp hd
      exact mem_biUnion.mpr ⟨{b,d},(odd_mem_edgePairs G B _).mpr
        ⟨b,d,hb,hdB,mem_cutNbrs.mp hdN,rfl⟩,mem_insert_self _ _⟩
    have hR := (card_le_card hRsub).trans card_biUnion_le
    have hS : (∑ P∈K,(id P).card)=2*K.card := by
      calc
        _ = ∑ P∈K,2 := by
          apply sum_congr rfl
          intro P hP
          exact (mem_powersetCard.mp (mem_filter.mp hP).1).2
        _ = _ := by simp [Nat.mul_comm]
    rwa [hS] at hR
  let X := (A\E)∪(B\R)
  have hXsub : X⊆H := by
    intro v hv
    rw [←hAB]
    exact (mem_union.mp hv).elim (fun h=>mem_union_left _ (mem_sdiff.mp h).1)
      (fun h=>mem_union_right _ (mem_sdiff.mp h).1)
  have hXsize : X.card+E.card+R.card=31 := by
    have hDis : Disjoint (A\E) (B\R) := hDis.mono sdiff_subset sdiff_subset
    have hAD := card_sdiff_add_card_eq_card hES
    have hBD := card_sdiff_add_card_eq_card (filter_subset _ _ : R⊆B)
    change (B\R).card+R.card=B.card at hBD
    change ((A\E)∪(B\R)).card+E.card+R.card=31
    rw [card_union_of_disjoint hDis]
    omega
  have hSize (C : ℕ) (U : Finset V) (hUH : U⊆H) (hU : ∀ v∈U, triangleCount G v≤C) :
      U.card≤(Icc 2 C : Finset ℕ).card := by
    have hSub : U.image (triangleCount G)⊆Icc 2 C := by
      intro n hn
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨hMin v (hUH hv),hU v hv⟩
    have hCnt := card_le_card hSub
    rwa [card_image_of_injOn (hInj.mono hUH)] at hCnt
  have hExtend {b : V} (hb : b∈B) (hBR : 0<(cutNbrs G b∩B).card) : b∉X := by
    intro h
    rcases mem_union.mp h with h|h
    · exact Finset.disjoint_left.mp hDis (mem_sdiff.mp h).1 hb
    · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hb,hBR⟩)
  obtain ⟨l',x,y,hLow',hx,hy,_,hL,hxBranch⟩ :=
    t33lo_both_clean_split_support_is_internal_branching G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hl' : l'∈lowTwo G := by simp [hLow']
  have hll : l'=l := by simpa [hl0] using hl'
  subst l'
  change 2≤(cutNbrs G x∩A).card at hxBranch
  have hxE : x∈E := mem_filter.mpr ⟨hx,hxBranch⟩
  have hxMissing := t33lo_both_clean_split_support_misses_at_most_one_branching G hF hShape hn ht hh
    c hMax q hBig hCleanA hCleanB hl hx hy hL hxBranch
  have hxMissing' : ((E\cutNbrs G x).erase x).card≤1 := by
    apply (card_le_card (t := A.filter (fun u=>u≠x ∧ ¬G.Adj x u ∧ 2≤(cutNbrs G u∩A).card)) ?_).trans hxMissing
    intro u hu
    obtain ⟨hux,hu⟩ := mem_erase.mp hu
    obtain ⟨huE,huN⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp huE).1,hux,fun h=>huN (mem_cutNbrs.mpr h),(mem_filter.mp huE).2⟩
  have hxDeg : 3≤(cutNbrs G x∩A).card := by
    have hs := card_sdiff_add_card_inter E (cutNbrs G x)
    have hM : x∈E\cutNbrs G x := mem_sdiff.mpr ⟨hxE,fun h=>(mem_cutNbrs.mp h).ne rfl⟩
    have he := card_erase_of_mem hM
    have hi : (E∩cutNbrs G x).card≤(cutNbrs G x∩A).card := card_le_card
      (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).2,hES (mem_inter.mp h).1⟩)
    omega
  have hDE : D⊆E := by
    intro v hv
    obtain ⟨ha,hd⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨ha,by omega⟩
  have hDEQ : D=E := eq_of_subset_of_card_le hDE (by omega)
  have hxD : x∈D := hDEQ.symm ▸ hxE
  have hD4 : (D.erase x).card=4 := by rw [card_erase_of_mem hxD,hdFive]
  obtain ⟨b₂,hb₂,b₃,hb₃,hb₂I,hb₃I,hb₂Deg,hb₃Deg,hb₂Rank,hb₃Rank,hb₂x,hb₃x,hPairs⟩ :=
    t33n_strong_support_partition_pairs G hF hShape hn ht hh c hMax q hBig hCleanA hCleanB
      hl hx hy hL hxBranch (by change 3≤(D.erase x).card; omega) hD4 hxD
  have hP2 : ((cutNbrs G b₂).erase x).card=2 := by rw [card_erase_of_mem (mem_cutNbrs.mpr hb₂x),hb₂Deg]
  have hQ2 : ((cutNbrs G b₃).erase x).card=2 := by rw [card_erase_of_mem (mem_cutNbrs.mpr hb₃x),hb₃Deg]
  obtain ⟨p,p',hpp,hP⟩ := card_eq_two.mp hP2
  obtain ⟨q₀,q',hqq,hQ⟩ := card_eq_two.mp hQ2
  have hPQ : Disjoint ({p,p'}:Finset V) {q₀,q'} := by
    have h := card_union_add_card_inter ({p,p'}:Finset V) {q₀,q'}
    change D.erase x=(cutNbrs G b₂).erase x∪(cutNbrs G b₃).erase x at hPairs
    rw [hP,hQ] at hPairs
    rw [←hPairs,hD4,card_pair hpp,card_pair hqq] at h
    exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hpq : p≠q₀ := fun e=>Finset.disjoint_left.mp hPQ (mem_insert_self p {p'})
    (e.symm ▸ mem_insert_self q₀ {q'})
  have hpq' : p≠q' := fun e=>Finset.disjoint_left.mp hPQ (mem_insert_self p {p'})
    (e.symm ▸ mem_insert_of_mem (mem_singleton_self q'))
  have hp'q : p'≠q₀ := fun e=>Finset.disjoint_left.mp hPQ (mem_insert_of_mem (mem_singleton_self p'))
    (e.symm ▸ mem_insert_self q₀ {q'})
  have hp'q' : p'≠q' := fun e=>Finset.disjoint_left.mp hPQ (mem_insert_of_mem (mem_singleton_self p'))
    (e.symm ▸ mem_insert_of_mem (mem_singleton_self q'))
  have hB₂Row : cutNbrs G b₂={x,p,p'} := by
    rw [←insert_erase (mem_cutNbrs.mpr hb₂x),hP]
  have hB₃Row : cutNbrs G b₃={x,q₀,q'} := by
    rw [←insert_erase (mem_cutNbrs.mpr hb₃x),hQ]
  have hB₂xE : ∀ r∈({p,p'}:Finset V), r∈D.erase x := by
    rw [hPairs,hP,hQ]
    exact subset_union_left
  have hB₃xE : ∀ r∈({q₀,q'}:Finset V), r∈D.erase x := by
    rw [hPairs,hP,hQ]
    exact subset_union_right
  have hPD : ∀ r∈({p,p'}:Finset V), r∈D := fun r hr=>mem_of_mem_erase (hB₂xE r hr)
  have hQD : ∀ r∈({q₀,q'}:Finset V), r∈D := fun r hr=>mem_of_mem_erase (hB₃xE r hr)
  have hNE {r : V} (hr : r∈D) : 3≤(cutNbrs G r∩A).card := (mem_filter.mp hr).2
  have hAvB {r : V} (hr : r∈A) : r∉B := fun h=>Finset.disjoint_left.mp hDis hr h
  let F := B.filter (fun b=>((cutNbrs G b)\B).card=3)
  let L := F.filter (fun b=>0<(cutNbrs G b∩B).card)
  let S : V→Finset V := fun b=>cutNbrs G b\B
  have hLF {b : V} (hb : b∈L) : b∈F := (mem_filter.mp hb).1
  have hLB {b : V} (hb : b∈L) : b∈B := (mem_filter.mp (hLF hb)).1
  have hLR {b : V} (hb : b∈L) : 0<(cutNbrs G b∩B).card := (mem_filter.mp hb).2
  have hLS {b : V} (hb : b∈L) : (S b).card=3 := (mem_filter.mp (hLF hb)).2
  have hLT {b : V} (hb : b∈L) : triangleCount G b≤6 := by
    have h1 := hLS hb
    change ((cutNbrs G b)\B).card=3 at h1
    have h2 := hBM b (hLB hb)
    have hp := card_sdiff_add_card_inter (cutNbrs G b) B
    have hDeg : (cutNbrs G b).card≤4 := by omega
    have hI := card_le_card (incidentPairImage_sub G b)
    rw [incidentPairImage_card,card_powersetCard] at hI
    exact hI.trans ((Nat.choose_le_choose 2 hDeg).trans (by decide))
  have hKeep {a b : V} (ha : a∈D) : 2≤((cutNbrs G a)\(B∪{a,b})).card := by
    have hL := hNE ha
    have hC : 2≤((cutNbrs G a∩A).erase b).card := by
      by_cases h : b∈cutNbrs G a∩A
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    refine hC.trans (card_le_card ?_)
    intro u hu
    obtain ⟨hne,hUI⟩ := mem_erase.mp hu
    obtain ⟨hUN,hUA⟩ := mem_inter.mp hUI
    refine mem_sdiff.mpr ⟨hUN,?_⟩
    intro hw
    rcases mem_union.mp hw with hB|hPair
    · exact hAvB hUA hB
    · simp only [mem_insert,mem_singleton] at hPair
      exact hPair.elim (mem_cutNbrs.mp hUN).ne.symm hne
  have hCross {a b : V} (ha : a∈({p,p'}:Finset V)) (hb : b∈({q₀,q'}:Finset V)) :
      ∃ w∈L, a∈S w ∧ b∈S w := by
    have hab : a≠b := fun h=>Finset.disjoint_left.mp hPQ ha (h.symm ▸ hb)
    have haA := hES (hDE (hPD a ha))
    have hbA := hES (hDE (hQD b hb))
    obtain ⟨w,hw,hwRow,hwa,hwb⟩ := t33k_requires_blocker G B hF (by omega) hCleanB
      (hAvB haA) (hAvB hbA) hab (hKeep (hPD a ha))
      (by simpa only [pair_comm] using (hKeep (b:=a) (hQD b hb)))
    refine ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hwRow⟩,?_⟩,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,hAvB haA⟩,
      mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hAvB hbA⟩⟩
    by_contra! h
    have hs := card_sdiff_add_card_inter (cutNbrs G w) B
    have hDeg : (cutNbrs G w).card=3 := by omega
    have hLo := hMin w (highSide_mem.mp hw).1
    have hHi := card_le_card (incidentPairImage_sub G w)
    rw [incidentPairImage_card,card_powersetCard,hDeg] at hHi
    have hCases : triangleCount G w=2 ∨ triangleCount G w=3 := by
      have h := hHi.trans (show (3:ℕ).choose 2≤3 by decide); omega
    rcases hCases with h|h
    · have he := hInj (highSide_mem.mp hw).1 (highSide_mem.mp hb₂).1 (h.trans hb₂Rank.symm)
      have hh : b∈cutNbrs G b₂ := mem_cutNbrs.mpr (he ▸ hwb)
      rw [hB₂Row] at hh
      rcases mem_insert.mp hh with h|h
      · exact (mem_erase.mp (hB₃xE b hb)).1 h
      · exact Finset.disjoint_left.mp hPQ h hb
    · have he := hInj (highSide_mem.mp hw).1 (highSide_mem.mp hb₃).1 (h.trans hb₃Rank.symm)
      have hh : a∈cutNbrs G b₃ := mem_cutNbrs.mpr (he ▸ hwa)
      rw [hB₃Row] at hh
      rcases mem_insert.mp hh with h|h
      · exact (mem_erase.mp (hB₂xE a ha)).1 h
      · exact Finset.disjoint_left.mp hPQ ha h
  have hPA := hCross (mem_insert_self p {p'}) (mem_insert_self q₀ {q'})
  have hPB := hCross (mem_insert_self p {p'}) (mem_insert_of_mem (mem_singleton_self q'))
  have hQA := hCross (mem_insert_of_mem (mem_singleton_self p')) (mem_insert_self q₀ {q'})
  have hQB := hCross (mem_insert_of_mem (mem_singleton_self p')) (mem_insert_of_mem (mem_singleton_self q'))
  have hThree {a b d : V} (ha : a∈B) (hb : b∈B) (hd : d∈B)
      (haX : a∉X) (hbX : b∉X) (hdX : d∉X)
      (hab : a≠b) (had : a≠d) (hbd : b≠d)
      (haT : triangleCount G a≤21) (hbT : triangleCount G b≤21)
      (hdT : triangleCount G d≤21) : False := by
    let Y := insert a (insert b (insert d X))
    have hY : Y⊆H := insert_subset (highSide_mem.mp ha).1
      (insert_subset (highSide_mem.mp hb).1 (insert_subset (highSide_mem.mp hd).1 hXsub))
    have hYR : ∀ v∈Y, triangleCount G v≤21 := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact haT
      rcases mem_insert.mp hv with rfl|hv
      · exact hbT
      rcases mem_insert.mp hv with rfl|hv
      · exact hdT
      exact (mem_union.mp hv).elim (fun h=>(hTA h).trans (by omega)) (fun h=>(hTB h).trans (by omega))
    have hCard : Y.card=X.card+3 := by
      change (insert a (insert b (insert d X))).card=_
      have h1 : a∉insert b (insert d X) := by simp [hab,had,haX]
      have h2 : b∉insert d X := by simp [hbd,hbX]
      rw [card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem hdX]
    have hC := hSize 21 Y hY hYR
    have hFin : (Icc 2 21 : Finset ℕ).card=20 := by decide
    omega
  by_cases hLC3 : 3≤L.card
  · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1<L.card by omega)
    have hp : ({a,b}:Finset V)⊆L := insert_subset ha (singleton_subset_iff.mpr hb)
    have he := card_sdiff_add_card_eq_card hp
    rw [card_pair hab] at he
    obtain ⟨d,hd⟩ := card_pos.mp (show 0<(L\{a,b}).card by omega)
    obtain ⟨hdL,hdN⟩ := mem_sdiff.mp hd
    exact hThree (hLB ha) (hLB hb) (hLB hdL)
      (hExtend (hLB ha) (hLR ha)) (hExtend (hLB hb) (hLR hb)) (hExtend (hLB hdL) (hLR hdL))
      hab (fun h=>hdN (h ▸ mem_insert_self a {b}))
      (fun h=>hdN (h ▸ mem_insert_of_mem (mem_singleton_self b)))
      ((hLT ha).trans (by decide)) ((hLT hb).trans (by decide)) ((hLT hdL).trans (by decide))
  have hLC : L.card=2 := by
    by_contra h
    have hOne : L.card≤1 := by omega
    obtain ⟨a,ha,hap,haq⟩ := hPA
    obtain ⟨b,hb,hbp',hbq'⟩ := hQB
    have he := card_le_one.mp hOne a ha b hb
    subst b
    have hAll : ({p,p',q₀,q'}:Finset V)⊆S a :=
      insert_subset hap (insert_subset hbp' (insert_subset haq (singleton_subset_iff.mpr hbq')))
    have hC := card_le_card hAll
    rw [card_insert_of_notMem (by simp [hpp,hpq,hpq']),card_insert_of_notMem (by simp [hp'q,hp'q']),
      card_pair hqq,hLS ha] at hC
    omega
  obtain ⟨a,b,hab,hLEq⟩ := card_eq_two.mp hLC
  have ha : a∈L := hLEq.symm ▸ mem_insert_self a {b}
  have hb : b∈L := hLEq.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  have hConvert {i j : V} (h : ∃ w∈L,i∈S w ∧ j∈S w) : i∈S a ∧ j∈S a ∨ i∈S b ∧ j∈S b := by
    obtain ⟨r,hr,h⟩ := h
    rw [hLEq] at hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inl h
    · obtain rfl := mem_singleton.mp hr
      exact Or.inr h
  have hRows := t33n_two_triples_cover_quad hpp hpq hpq' hp'q hp'q' hqq (S a) (S b)
    (hLS ha) (hLS hb) (hConvert hPA) (hConvert hPB) (hConvert hQA) (hConvert hQB)
  have hPp : p∈E := hDE (hPD p (mem_insert_self p {p'}))
  have hPp' : p'∈E := hDE (hPD p' (mem_insert_of_mem (mem_singleton_self p')))
  have hQq : q₀∈E := hDE (hQD q₀ (mem_insert_self q₀ {q'}))
  have hQq' : q'∈E := hDE (hQD q' (mem_insert_of_mem (mem_singleton_self q')))
  have hSR : S a⊆E ∧ S b⊆E := by
    rcases hRows with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    all_goals rw [ha,hb]
    all_goals exact ⟨insert_subset (by assumption) (insert_subset (by assumption) (singleton_subset_iff.mpr (by assumption))),
      insert_subset (by assumption) (insert_subset (by assumption) (singleton_subset_iff.mpr (by assumption)))⟩

  obtain ⟨T,hT,hTN⟩ : ∃ T∈(cutNbrs G b₂).powersetCard 2,
      T∉incidentPairImage G b₂ := by
    by_contra! h
    have hS := card_le_card h
    rw [card_powersetCard,hb₂Deg,incidentPairImage_card,hb₂Rank] at hS
    exact (by decide : ¬((3:ℕ).choose 2≤2)) hS
  obtain ⟨hTSub,hTc⟩ := mem_powersetCard.mp hT
  have hTN' : T∈N := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTSub.trans (by
      rw [hB₂Row]; exact insert_subset hxE (insert_subset hPp (singleton_subset_iff.mpr hPp'))),hTc⟩,?_⟩
    intro hClique
    apply hTN
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hTc
    rw [odd_incidentPairImage_eq_edgePairs]
    exact (odd_mem_edgePairs G (cutNbrs G b₂) _).mpr ⟨i,j,hTSub (mem_insert_self _ _),
      hTSub (mem_insert_of_mem (mem_singleton_self _)),
      hClique (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hij,rfl⟩
  have hNQ : N={T} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hTN') (by simpa)
  have hxP : x≠p := (mem_erase.mp (hB₂xE p (mem_insert_self p {p'}))).1.symm
  have hxP' : x≠p' := (mem_erase.mp (hB₂xE p' (mem_insert_of_mem (mem_singleton_self p')))).1.symm
  have hxQ : x≠q₀ := (mem_erase.mp (hB₃xE q₀ (mem_insert_self q₀ {q'}))).1.symm
  have hxQ' : x≠q' := (mem_erase.mp (hB₃xE q' (mem_insert_of_mem (mem_singleton_self q')))).1.symm
  have hTS : T⊆S a ↔ T⊆S b := by
    by_cases hxT : x∈T
    · have hNo : x∉S a ∧ x∉S b := by
        rcases hRows with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
        all_goals simp [ha,hb,hxP,hxP',hxQ,hxQ']
      exact ⟨fun h=>False.elim (hNo.1 (h hxT)),fun h=>False.elim (hNo.2 (h hxT))⟩
    · have hTP : T={p,p'} := by
        apply eq_of_subset_of_card_le
        · intro r hr
          have hz := hTSub hr
          rw [hB₂Row] at hz
          exact (mem_insert.mp hz).resolve_left (fun h=>hxT (h ▸ hr))
        · rw [hTc,card_pair hpp]
      rw [hTP]
      rcases hRows with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
      all_goals simp [ha,hb,insert_subset_iff,singleton_subset_iff,hpp,hpp.symm,hpq,hpq',hp'q,hp'q']
  have hUE := t33n_three_row_edges_with_unique_missing G E (S a) T hSR.1 (hLS ha) hNQ
  have hWE := t33n_three_row_edges_with_unique_missing G E (S b) T hSR.2 (hLS hb) hNQ
  have hCounts : (adjacentPairFamily G (S a)).card=(adjacentPairFamily G (S b)).card := by
    by_cases h : T⊆S a
    · rw [if_pos h] at hUE
      rw [if_pos (hTS.mp h)] at hWE
      omega
    · rw [if_neg h] at hUE
      rw [if_neg (fun hh=>h (hTS.mpr hh))] at hWE
      omega
  have hNoAB : ¬G.Adj a b := by
    intro h
    exact hab (hInj (highSide_mem.mp (hLB ha)).1 (highSide_mem.mp (hLB hb)).1
      (t33n_linked_same_row_edges_rank G B (hLB ha) (hLB hb) h
        (hBM a (hLB ha)) (hBM b (hLB hb)) hCounts))
  obtain ⟨d,hd⟩ := card_pos.mp (hLR ha)
  have hdB := (mem_inter.mp hd).2
  have had := mem_cutNbrs.mp (mem_inter.mp hd).1
  have hdNe : b≠d := by intro h; subst d; exact hNoAB had
  have hdNoL := t33lo_clean_large_linked_small_avoids_low G hF ht c hMax q hBig hCleanA hdB
      (hLB ha) had.symm hl
  have hdNoX : ¬G.Adj d x := fun hdx=>
    t33lo_split_support_has_no_regular_linked_small G c hMax hF q hBig ht hx hy hl hL
      hdB (hLB ha) hdx had.symm (fun a ha _=>hCleanA a ha)
  have hh := t33n_matched_triangle_bound_without_support G A B H hAB hl hZ hCover
    hdB (hLB ha) had.symm hdNoL hdNoX (hBM d hdB) (hLS ha) hDis
  have hDel := t33n_edge_erase_charge G A hx
  change _≤J.card at hDel
  exact hThree (hLB ha) (hLB hb) hdB (hExtend (hLB ha) (hLR ha))
    (hExtend (hLB hb) (hLR hb))
    (hExtend hdB (card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hLB ha⟩⟩))
    hab had.ne hdNe ((hLT ha).trans (by decide)) ((hLT hb).trans (by decide)) (by omega)

#print axioms t33lo_both_clean_four_edges_cannot_have_five_branch
end Wowii384b.Kernel


namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem t33lo_both_clean_small_side_at_least_five_edges
    (G : SimpleGraph V) (hF : Fails G) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=33) (hh : (highVertices G).card=31)
    (c : V→Bool) (hMax : ∀ d, cutScore G d≤cutScore G c)
    (q : Bool) (hBig : (highSide G c q).card=16)
    (hCleanA : ∀ a∈highSide G c q, 3≤((cutNbrs G a)\highSide G c q).card)
    (hCleanB : ∀ b∈highSide G c (!q), 3≤((cutNbrs G b)\highSide G c (!q)).card) :
    5≤(adjacentPairFamily G (highSide G c (!q))).card := by
  let A := highSide G c q
  let K := adjacentPairFamily G (highSide G c (!q))
  let E := A.filter (fun a=>2≤(cutNbrs G a∩A).card)
  let D := A.filter (fun a=>3≤(cutNbrs G a∩A).card)
  change 5≤K.card
  by_contra! h
  have hFour := t33lo_both_clean_small_side_at_least_four_edges
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  change 4≤K.card at hFour
  have hK : K.card=4 := by omega
  have hEFive := (t33lo_both_clean_four_edges_forces_branching_five_and_near_complete
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB hK).1
  change 5≤E.card at hEFive
  have hEraw := t33lo_both_clean_large_branching_card_and_missing_pairs
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB
  have hESix : E.card≤6 := hEraw.1
  by_cases he : E.card=5
  · exact t33lo_both_clean_four_edges_cannot_have_five_branch
      G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB hK he
  have heSix : E.card=6 := by omega
  by_cases hd : D.card≤3
  · exact t33lo_both_clean_four_edges_cannot_have_six_branch_at_most_three_strong
      G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB hK heSix hd
  have hD5 : D.card≤5 := (t33lo_both_clean_large_strong_vertices_le_five
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB).1
  have hD4 : D.card≠4 := hEraw.2.2.1 heSix
  have hdFive : D.card=5 := by omega
  exact t33lo_both_clean_four_edges_cannot_have_six_branch_five_strong
    G hF hc hShape hn ht hh c hMax q hBig hCleanA hCleanB hK heSix hdFive

#print axioms t33lo_both_clean_small_side_at_least_five_edges
end Wowii384b.Kernel

