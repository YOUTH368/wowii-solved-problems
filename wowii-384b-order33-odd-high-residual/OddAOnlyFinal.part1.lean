import OddAOnlyReduction

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

noncomputable def oddAOnlyMissing (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powersetCard 2\adjacentPairFamily G S

noncomputable def oddAOnlyBadPairs (P S : Finset V) (u : V) : Finset (Finset V) :=
  (S\P).image (fun v=>({u,v}:Finset V))

theorem oddAOnly_bad_pairs_card
    (G : SimpleGraph V) (S P : Finset V) (hS : S.card=6) (hP : P.card=2) (hPS : P⊆S)
    {u : V} (hu : u∈P) (hBad : ∀ v∈S\P, ¬G.Adj u v) :
    (oddAOnlyBadPairs P S u).card=4 ∧ oddAOnlyBadPairs P S u⊆oddAOnlyMissing G S := by
  classical
  have hInj : Set.InjOn (fun v=>({u,v}:Finset V)) (↑(S\P):Set V) := by
    intro a ha b hb he
    have hau : a≠u := fun e=>(mem_sdiff.mp (mem_coe.mp ha)).2 (e.symm ▸ hu)
    change ({u,a}:Finset V)={u,b} at he
    have haB : a∈({u,b}:Finset V) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp haB).resolve_left hau)
  refine ⟨?_,?_⟩
  · rw [oddAOnlyBadPairs,card_image_of_injOn hInj,card_sdiff_of_subset hPS,hS,hP]
  · intro T hT
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hT
    have hvu : v≠u := fun e=>(mem_sdiff.mp hv).2 (e.symm ▸ hu)
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hPS hu)
      (singleton_subset_iff.mpr (mem_sdiff.mp hv).1),by simp [hvu.symm]⟩,?_⟩
    intro h
    exact hBad v hv ((mem_filter.mp h).2 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) hvu.symm)

theorem oddAOnly_two_bad_pairs_force_seven
    (G : SimpleGraph V) (S P Q : Finset V) (hS : S.card=6) (hP : P.card=2) (hQ : Q.card=2)
    (hPS : P⊆S) (hQS : Q⊆S)
    {u w : V} (hu : u∈P) (hw : w∈Q) (huw : u≠w)
    (hBadU : ∀ v∈S\P, ¬G.Adj u v) (hBadW : ∀ v∈S\Q, ¬G.Adj w v) :
    7≤(oddAOnlyMissing G S).card := by
  classical
  let E := oddAOnlyBadPairs P S u
  let F := oddAOnlyBadPairs Q S w
  obtain ⟨hEC,hE⟩ := oddAOnly_bad_pairs_card G S P hS hP hPS hu hBadU
  obtain ⟨hFC,hF⟩ := oddAOnly_bad_pairs_card G S Q hS hQ hQS hw hBadW
  have hI : E∩F⊆({({u,w}:Finset V)}:Finset (Finset V)) := by
    intro T hT
    obtain ⟨he,hf⟩ := mem_inter.mp hT
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    obtain ⟨y,hy,hfy⟩ := mem_image.mp hf
    have hwT : w∈T := hfy ▸ mem_insert_self _ _
    have hT' : w∈({u,x}:Finset V) := hex.symm ▸ hwT
    have hEq := mem_singleton.mp ((mem_insert.mp hT').resolve_left huw.symm)
    exact mem_singleton.mpr (hex.symm.trans (congrArg (fun t=>({u,t}:Finset V)) hEq.symm))
  have hIC := card_le_card hI
  rw [card_singleton] at hIC
  have hUF := card_le_card (union_subset hE hF)
  have hCE := card_union_add_card_inter E F
  change E.card=4 at hEC
  change F.card=4 at hFC
  change (E∪F).card≤(oddAOnlyMissing G S).card at hUF
  omega

theorem oddAOnly_pair_ready_of_few_missing
    (G : SimpleGraph V) (S P : Finset V) (hS : S.card=6) (hP : P.card=2) (hPS : P⊆S)
    (hM : (oddAOnlyMissing G S).card≤3) :
    ∀ v∈P, ∃ w∈S\P,G.Adj v w := by
  intro v hv
  by_contra hn
  have hBad : ∀ w∈S\P, ¬G.Adj v w := fun w hw h=>hn ⟨w,hw,h⟩
  obtain ⟨hC,hSub⟩ := oddAOnly_bad_pairs_card G S P hS hP hPS hv hBad
  have hLe := card_le_card hSub
  omega

theorem oddAOnly_two_distinct_pair_groups_not_both_unready
    (G : SimpleGraph V) (S P Q : Finset V) (hS : S.card=6) (hP : P.card=2) (hQ : Q.card=2)
    (hPS : P⊆S) (hQS : Q⊆S) (hD : Disjoint P Q)
    (hM : (oddAOnlyMissing G S).card≤6) :
    (∀ v∈P, ∃ w∈S\P,G.Adj v w) ∨ (∀ v∈Q, ∃ w∈S\Q,G.Adj v w) := by
  classical
  by_contra hn
  have h1 : ¬(∀ v∈P, ∃ w∈S\P,G.Adj v w) := fun e=>hn (Or.inl e)
  have h2 : ¬(∀ v∈Q, ∃ w∈S\Q,G.Adj v w) := fun e=>hn (Or.inr e)
  push Not at h1 h2
  obtain ⟨v,hv,hBadV⟩ := h1
  obtain ⟨w,hw,hBadW⟩ := h2
  have hne : v≠w := fun e=>Finset.disjoint_left.mp hD hv (e.symm ▸ hw)
  have h := oddAOnly_two_bad_pairs_force_seven G S P Q hS hP hQ hPS hQS hv hw hne hBadV hBadW
  omega

#print axioms oddAOnly_bad_pairs_card
#print axioms oddAOnly_two_bad_pairs_force_seven
#print axioms oddAOnly_pair_ready_of_few_missing
#print axioms oddAOnly_two_distinct_pair_groups_not_both_unready
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem terminal_small_fragile_spec {w : V} (hw : w∈f.fragile (!f.large)) :
    (cutNbrs G w).card=3 ∧ cutNbrs G w⊆highVertices G ∧
    (triangleCount G w=2 ∨ triangleCount G w=3) := by
  classical
  have hAs : (highSide G f.color f.large).card+1=((countSet G).card+1)/2 := by
    rw [f.sizeA,f.t]
  have hDeg := odd_small_fragile_degree_three G f.color f.maximum f.large hAs f.fail hw
  have hOrd := f.ordinary_triangleCount (mem_union_right _ hw) (by omega)
  have hwS := (mem_filter.mp hw).1
  have hwR := (mem_filter.mp hw).2
  change ((cutNbrs G w)\f.side (!f.large)).card=2 at hwR
  refine ⟨hDeg,?_,hOrd⟩
  have hN:=f.n
  have hH:=f.h
  have hT:=f.t
  obtain ⟨hZero,hCount,_⟩ := canonical_high_two_below_count G f.shape (by omega) (by omega)
  obtain ⟨z,z',hZ,_,hPart,hCover⟩ := odd_canonical_zero_partition G f.shape hZero
  have hLow : lowTwo G=({f.p,f.q,f.l}:Finset V) := by
    symm
    exact eq_of_subset_of_card_le (insert_subset f.lowP (insert_subset f.lowQ (singleton_subset_iff.mpr f.lowL)))
      (by simp [f.pq,f.lp.symm,f.lq.symm]; omega)
  have hDis := f.side_disjoint f.large
  have hNoSplit (a : V) (ha : a∈lowTwo G) {x y : V} (hx : x∈f.side f.large)
      (hy : y∈f.side (!f.large)) (hA : cutNbrs G a={x,y}) : ¬ G.Adj w a := by
    intro had
    have hC : f.color x≠f.color y := by
      rw [(highSide_mem.mp hx).2,(highSide_mem.mp hy).2]
      cases f.large <;> decide
    have h3 := lowTwo_support_effective_outside_at_least_three G f.color f.maximum ha
      (f.side_high hwS) hA hC had.symm
    rw [(highSide_mem.mp hwS).2] at h3
    change 3≤((cutNbrs G w)\f.side (!f.large)).card at h3
    omega
  intro v hv
  rcases hCover v with h|h|he
  · exact h
  · rw [hLow,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · have he := mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm
      rw [f.nbrP,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact (Finset.disjoint_left.mp hDis f.supportA hwS).elim
      · exact (Finset.disjoint_left.mp hDis f.supportA' hwS).elim
    · exact (hNoSplit f.q f.lowQ f.splitA f.splitB f.nbrQ (mem_cutNbrs.mp hv)).elim
    · exact (hNoSplit f.l f.lowL f.splitA' f.splitB' f.nbrL (mem_cutNbrs.mp hv)).elim
  · subst v
    have he := triangle_count_le_of_low_neighbor G w z (mem_cutNbrs.mp hv)
    rw [hDeg,hZ,card_singleton] at he
    have hOne : (3-1:ℕ).choose 2+(1-1)=1 := by decide
    rw [hOne] at he
    omega

theorem terminal_small_fragile_cross_card {w : V} (hw : w∈f.fragile (!f.large)) :
    (cutNbrs G w∩f.side f.large).card=2 := by
  have hEq : cutNbrs G w∩f.side f.large=cutNbrs G w\f.side (!f.large) := by
    ext v
    rw [mem_inter,mem_sdiff]
    exact ⟨fun ⟨h,ha⟩=>⟨h,fun hb=>Finset.disjoint_left.mp (f.side_disjoint f.large) ha hb⟩,
      fun ⟨h,hb⟩=>⟨h,(mem_union.mp ((f.side_union f.large).symm ▸ (f.terminal_small_fragile_spec hw).2.1 h)).resolve_right hb⟩⟩
  rw [hEq]
  exact (mem_filter.mp hw).2

theorem terminal_small_fragile_has_mate {w : V} (hw : w∈f.fragile (!f.large)) :
    (cutNbrs G w∩f.side (!f.large)).Nonempty := by
  have hDeg := (f.terminal_small_fragile_spec hw).1
  have hRow := (mem_filter.mp hw).2
  change ((cutNbrs G w)\f.side (!f.large)).card=2 at hRow
  have hSplit := card_sdiff_add_card_inter (cutNbrs G w) (f.side (!f.large))
  exact card_pos.mp (by omega)

theorem terminal_small_fragile_not_mates
    {v w : V} (hv : v∈f.fragile (!f.large)) (hw : w∈f.fragile (!f.large))
    (hDis : Disjoint (cutNbrs G v∩f.side f.large) (cutNbrs G w∩f.side f.large)) : ¬G.Adj v w := by
  intro had
  let A := f.side f.large
  let B := f.side (!f.large)
  have hvB : v∈B := (mem_filter.mp hv).1
  have hwB : w∈B := (mem_filter.mp hw).1
  have hEq : cutNbrs G v∩B={w} := by
    have hDeg := (f.terminal_small_fragile_spec hv).1
    have hRow := (mem_filter.mp hv).2
    change ((cutNbrs G v)\B).card=2 at hRow
    have hSplit := card_sdiff_add_card_inter (cutNbrs G v) B
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_cutNbrs.mpr had,hwB⟩))
      (by rw [card_singleton]; omega)
  have hCap := triangleCount_le_pairs_add_of_common_bound G B A v 0
    (fun T hT=>by
      intro u hu
      have hCl := mem_triangleFamily.mp hT
      rw [union_comm,f.side_union f.large]
      exact (f.terminal_small_fragile_spec hv).2.1 (mem_cutNbrs.mpr (hCl.1.isClique hCl.2
        (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm)))
    (by rw [hEq,card_singleton])
    (by
      intro a ha hd
      have he : a∈cutNbrs G v∩B := mem_inter.mpr ⟨mem_cutNbrs.mpr hd,ha⟩
      rw [hEq,mem_singleton] at he
      subst a
      have hEmpty : (cutNbrs G v∩cutNbrs G w)∩A=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨hh,h3⟩ := mem_inter.mp hr
        obtain ⟨h1,h2⟩ := mem_inter.mp hh
        exact Finset.disjoint_left.mp hDis (mem_inter.mpr ⟨h1,h3⟩) (mem_inter.mpr ⟨h2,h3⟩)
      rw [hEmpty,card_empty])
  have hE : (adjacentPairFamily G (cutNbrs G v∩A)).card≤1 := by
    have he : (adjacentPairFamily G (cutNbrs G v∩A)).card≤((cutNbrs G v∩A).powersetCard 2).card := by
      classical
      exact card_filter_le _ _
    rw [card_powersetCard,f.terminal_small_fragile_cross_card hv] at he
    exact he.trans_eq (by decide)
  have ho := (f.terminal_small_fragile_spec hv).2.2
  omega

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

noncomputable def terminalGroup (r s : V) (i : Fin 3) : Finset V :=
  ![({f.hs,f.ht}:Finset V),cutNbrs G r∩f.side f.large,cutNbrs G s∩f.side f.large] i
def terminalRet (r s : V) (i : Fin 3) : V := ![f.p,r,s] i

theorem terminal_groups_layout {r s : V} (hrs : r≠s)
    (hF : f.fragile (!f.large)={r,s}) (hSix : (f.exceptional f.large).card=6) :
    (∀ i, (f.terminalGroup r s i).card=2) ∧
      (∀ i, f.terminalGroup r s i⊆f.exceptional f.large) ∧
      (∀ i j, i≠j → Disjoint (f.terminalGroup r s i) (f.terminalGroup r s j)) ∧
      Function.Injective (f.terminalRet r s) := by
  classical
  let P := f.terminalGroup r s 0
  let Q := f.terminalGroup r s 1
  let R := f.terminalGroup r s 2
  let E := f.exceptional f.large
  have hr : r∈ f.fragile (!f.large) := by rw [hF]; simp
  have hs : s∈ f.fragile (!f.large) := by rw [hF]; simp
  have hPC : P.card=2 := by simp [P,terminalGroup,f.supportNe]
  have hQC : Q.card=2 := f.terminal_small_fragile_cross_card hr
  have hRC : R.card=2 := f.terminal_small_fragile_cross_card hs
  have hEx : E=P∪Q∪R := by
    change f.exceptional f.large=_
    rw [exceptional,if_pos rfl,hF]
    ext v
    simp [P,Q,R,terminalGroup]
  have hPQ : Disjoint P Q := by
    have h1 := card_union_add_card_inter P Q
    have h2 : (P∪Q∪R).card≤(P∪Q).card+R.card := card_union_le _ _
    rw [←hEx,hSix] at h2
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hPQ_R : Disjoint (P∪Q) R := by
    have h1 := card_union_add_card_inter (P∪Q) R
    rw [←hEx,hSix,card_union_of_disjoint hPQ] at h1
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have hPR : Disjoint P R := hPQ_R.mono_left (subset_union_left)
  have hQR : Disjoint Q R := hPQ_R.mono_left (subset_union_right)
  have hpR : f.p≠r := fun e=>f.p_not_side (!f.large) (e.symm ▸ (mem_filter.mp hr).1)
  have hpS : f.p≠s := fun e=>f.p_not_side (!f.large) (e.symm ▸ (mem_filter.mp hs).1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hPC
    · exact hQC
    · exact hRC
  · intro i
    change _⊆E
    rw [hEx]
    fin_cases i
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hPQ
    · exact hPR
    · exact hPQ.symm
    · exact (hne rfl).elim
    · exact hQR
    · exact hPR.symm
    · exact hQR.symm
    · exact (hne rfl).elim
  · intro i j he
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; simp only [terminalRet] at he; exact (by first | exact hpR he | exact hpR he.symm | exact hpS he | exact hpS he.symm | exact hrs he | exact hrs he.symm))

theorem terminal_ready_group_blocker {r s : V} (hF : f.fragile (!f.large)={r,s})
    (hC : ∀ i, (f.terminalGroup r s i).card=2)
    (hSub : ∀ i, f.terminalGroup r s i⊆f.exceptional f.large)
    (hD : ∀ i j, i≠j → Disjoint (f.terminalGroup r s i) (f.terminalGroup r s j))
    (_hRet : Function.Injective (f.terminalRet r s)) (i : Fin 3)
    (hReady : ∀ v∈f.terminalGroup r s i, ∃ w∈f.exceptional f.large\f.terminalGroup r s i,G.Adj v w) :
    ∃ w∈f.side (!f.large), ((cutNbrs G w)\f.side (!f.large)).card=3 ∧
      ∀ v∈f.terminalGroup r s i,G.Adj w v := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let P := f.baseline (!f.large)
  let E := f.exceptional f.large
  let grp := f.terminalGroup r s
  let ret := f.terminalRet r s
  have hj : (!f.large)≠f.large := by cases f.large <;> decide
  have hPB : P=insert f.p B := by dsimp only [P]; rw [baseline,if_neg hj]
  have hPBsub : Disjoint P A := by simpa only [Bool.not_not] using f.opposite_disjoint_baseline (!f.large)
  have hrB : r∈B := by
    have h : r∈f.fragile (!f.large) := by rw [hF]; simp
    exact (mem_filter.mp h).1
  have hsB : s∈B := by
    have h : s∈f.fragile (!f.large) := by rw [hF]; simp
    exact (mem_filter.mp h).1
  have hRetIn (j : Fin 3) : ret j∈P := by
    rw [hPB]
    fin_cases j
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem hrB
    · exact mem_insert_of_mem hsB
  have hGrpAdj (j : Fin 3) (v : V) (hv : v∈grp j) : G.Adj (ret j) v := by
    fin_cases j
    · exact mem_cutNbrs.mp (f.nbrP.symm ▸ hv)
    · exact mem_cutNbrs.mp (mem_inter.mp hv).1
    · exact mem_cutNbrs.mp (mem_inter.mp hv).1
  have hGrpNo (j : Fin 3) (v : V) (hv : v∈grp i) (hji : j≠i) :
      ¬ G.Adj (ret j) v := by
    intro had
    have hvA : v∈A := f.exceptional_sub f.large (hSub i hv)
    have he : v∈grp j := by
      fin_cases j
      · change v∈({f.hs,f.ht}:Finset V)
        rw [←f.nbrP]
        exact mem_cutNbrs.mpr had
      · exact mem_inter.mpr ⟨mem_cutNbrs.mpr had,hvA⟩
      · exact mem_inter.mpr ⟨mem_cutNbrs.mpr had,hvA⟩
    exact Finset.disjoint_left.mp (hD j i hji) he hv
  obtain ⟨a,b,hab,hGrp⟩ := card_eq_two.mp (hC i)
  have ha : a∈grp i := by dsimp only [grp]; rw [hGrp]; simp
  have hb : b∈grp i := by dsimp only [grp]; rw [hGrp]; simp
  have hAOut (v : V) (hv : v∈E) : v∉P := fun h =>
    Finset.disjoint_left.mp hPBsub h (f.exceptional_sub f.large hv)
  have hMate (v : V) (hv : v∈grp i) : ∃ w, w∉P ∧ w≠a ∧ w≠b ∧ G.Adj v w := by
    obtain ⟨w,hw,hadj⟩ := hReady v hv
    have hwN := (mem_sdiff.mp hw).2
    exact ⟨w,hAOut w (mem_sdiff.mp hw).1,fun e=>hwN (e ▸ ha),fun e=>hwN (e ▸ hb),hadj⟩
  have hB := f.baseline_omit (!f.large)
  have hRow (v : V) (hv : v∈P.erase (ret i)) :
      3≤((cutNbrs G v)\P).card ∨
      (2≤((cutNbrs G v)\P).card ∧ ¬G.Adj v a ∧ ¬G.Adj v b) := by
    by_cases h3 : 3≤((cutNbrs G v)\P).card
    · exact Or.inl h3
    · have hvP := (mem_erase.mp hv).2
      have h2 : 2≤((cutNbrs G v)\P).card := by
        obtain ⟨u,w,hu,hw,hne,ha',hb'⟩ := hB v hvP
        exact one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr ha',hu⟩,
          w,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hb',hw⟩,hne⟩
      have h2' : ((cutNbrs G v)\P).card=2 := by omega
      have hex : ∃ j : Fin 3, v=ret j := by
        rw [hPB,mem_insert] at hvP
        rcases hvP with rfl|hvB
        · exact ⟨0,rfl⟩
        · have hFB : v∈f.fragile (!f.large) := by
            apply mem_filter.mpr
            exact ⟨hvB,(f.row_equality (!f.large) hvB).symm ▸ h2'⟩
          rw [hF,mem_insert,mem_singleton] at hFB
          exact hFB.elim (fun e=>⟨1,e⟩) (fun e=>⟨2,e⟩)
      obtain ⟨j,rfl⟩ := hex
      have hji : j≠i := fun he=>(mem_erase.mp hv).1 (congrArg ret he)
      exact Or.inr ⟨h2,hGrpNo j a ha hji,hGrpNo j b hb hji⟩
  have hFail (T : Finset V) (hT : CanOmit G T) : T.card≤P.card := by
    by_contra hn
    apply f.fail
    refine ⟨T,hT,?_⟩
    rw [f.t]
    have he : P.card=15 := f.baseline_card _
    omega
  obtain ⟨w,hw,_,h3,hwa,hwb⟩ := pair_forces_row_three_blocker G P (ret i) a b
    (hRetIn i) ∅ (hAOut a (hSub i ha)) (hAOut b (hSub i hb)) hab
    (hGrpAdj i a ha) (hGrpAdj i b hb) (hMate a ha) (hMate b hb) hRow
    (fun _ _ e=>by simp at e) hFail
  have hwB : w∈B := by
    by_contra hwN
    obtain ⟨_,rfl⟩ := f.extra_is_p (mem_erase.mp hw).2 hwN
    have h := f.extra_has_row_two hj
    change ((cutNbrs G f.p)\P).card=2 at h
    omega
  refine ⟨w,hwB,(f.row_equality (!f.large) hwB).symm ▸ h3,?_⟩
  intro v hv
  change v∈f.terminalGroup r s i at hv
  rw [hGrp,mem_insert,mem_singleton] at hv
  exact hv.elim (fun e=>e.symm ▸ hwa) (fun e=>e.symm ▸ hwb)

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

noncomputable def terminalRows : Finset V :=
  (f.side (!f.large)).filter (fun v=>((cutNbrs G v)\f.side (!f.large)).card=3)

theorem terminal_reserved_blockers {r s : V} (hF : f.fragile (!f.large)={r,s})
    (hC : ∀ i, (f.terminalGroup r s i).card=2)
    (hSub : ∀ i, f.terminalGroup r s i⊆f.exceptional f.large)
    (hD : ∀ i j, i≠j → Disjoint (f.terminalGroup r s i) (f.terminalGroup r s j))
    (hRet : Function.Injective (f.terminalRet r s)) (J : Finset (Fin 3))
    (hReady : ∀ i∈J, ∀ v∈f.terminalGroup r s i, ∃ w∈f.exceptional f.large\f.terminalGroup r s i,G.Adj v w) :
    ∃ D : Finset V, D⊆f.terminalRows ∧ D.card=J.card ∧
      ∀ w∈D, 2≤(cutNbrs G w∩f.exceptional f.large).card := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let K := f.exceptional f.large
  have hChoose (i : {i // i∈J}) : ∃ w∈f.terminalRows, ∀ v∈f.terminalGroup r s i.val,G.Adj w v := by
    obtain ⟨w,hw,h3,had⟩ := f.terminal_ready_group_blocker hF hC hSub hD hRet i.val (hReady i.val i.property)
    exact ⟨w,mem_filter.mpr ⟨hw,h3⟩,had⟩
  choose b hb hAdj using hChoose
  let D := J.attach.image b
  refine ⟨D,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hb i
  · have hInj : Function.Injective b := by
      intro i j he
      apply Subtype.ext
      by_contra hNe
      have hG := hD i.val j.val hNe
      have hGb (u : Fin 3) (hAd : ∀ v∈f.terminalGroup r s u, G.Adj (b i) v) :
          f.terminalGroup r s u⊆cutNbrs G (b i)\B := by
        intro v hv
        exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hAd v hv),
          fun h=>Finset.disjoint_left.mp (f.side_disjoint f.large) (f.exceptional_sub f.large (hSub u hv)) h⟩
      have hU : f.terminalGroup r s i.val ∪ f.terminalGroup r s j.val⊆cutNbrs G (b i)\B :=
        union_subset (hGb _ (hAdj i)) (hGb _ (he.symm ▸ hAdj j))
      have hCard := card_le_card hU
      rw [card_union_of_disjoint hG,hC _,hC _] at hCard
      have h3 := (mem_filter.mp (hb i)).2
      change ((cutNbrs G (b i))\B).card=3 at h3
      omega
    change (J.attach.image b).card=J.card
    rw [card_image_of_injective _ hInj,card_attach]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    have hG : f.terminalGroup r s i.val⊆cutNbrs G (b i)∩K := by
      intro v hv
      exact mem_inter.mpr ⟨mem_cutNbrs.mpr (hAdj i v hv),hSub _ hv⟩
    exact (hC i.val).symm.trans_le (card_le_card hG)

theorem terminal_reserved_regular_neighbor_cap
    {w : V} (hw : w∈f.terminalRows)
    (hTwo : 2≤(cutNbrs G w∩f.exceptional f.large).card) :
    (cutNbrs G w∩(f.side f.large\f.exceptional f.large)).card≤1 := by
  let A := f.side f.large
  let B := f.side (!f.large)
  let K := f.exceptional f.large
  let X := cutNbrs G w∩K
  let Y := cutNbrs G w∩(A\K)
  have hD : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2)
  have hS : X∪Y⊆cutNbrs G w\B := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun he=>
        Finset.disjoint_left.mp (f.side_disjoint f.large) (f.exceptional_sub f.large (mem_inter.mp h).2) he⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun he=>
        Finset.disjoint_left.mp (f.side_disjoint f.large) (mem_sdiff.mp (mem_inter.mp h).2).1 he⟩
  have h := card_le_card hS
  have h3 := (mem_filter.mp hw).2
  change ((cutNbrs G w)\B).card=3 at h3
  rw [card_union_of_disjoint hD,h3] at h
  change 2≤X.card at hTwo
  change Y.card≤1
  omega

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem terminal_rows_small (hEB : f.exceptional (!f.large)=∅)
    (hFB : (f.fragile (!f.large)).card=2) :
    Disjoint f.terminalRows (f.fragile (!f.large)) ∧
    f.terminalRows.card≤3 ∧
    ∀ w∈f.terminalRows, triangleCount G w≤6 := by
  classical
  have hDis : Disjoint f.terminalRows (f.fragile (!f.large)) := by
    apply Finset.disjoint_left.mpr
    intro w h1 h2
    have h3 := (mem_filter.mp h1).2
    have h4 := (mem_filter.mp h2).2
    change ((cutNbrs G w)\f.side (!f.large)).card=3 at h3
    change ((cutNbrs G w)\f.side (!f.large)).card=2 at h4
    omega
  have hLow (w : V) (hw : w∈f.terminalRows) : triangleCount G w≤6 := by
    obtain ⟨hwB,h3⟩ := mem_filter.mp hw
    change ((cutNbrs G w)\f.side (!f.large)).card=3 at h3
    have hI := f.regular_internal_le_one hwB (by rw [hEB]; exact notMem_empty _)
    have hSplit := card_sdiff_add_card_inter (cutNbrs G w) (f.side (!f.large))
    exact (triangleCount_le_choose_cutNbrs G w).trans
      ((Nat.choose_le_choose 2 (by omega : (cutNbrs G w).card≤4)).trans_eq (by decide))
  have hSub : f.terminalRows∪f.fragile (!f.large)⊆ (highVertices G).filter (fun w=>triangleCount G w≤6) := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact mem_filter.mpr ⟨f.side_high (mem_filter.mp hw).1,hLow w hw⟩
    · have ht := (f.terminal_small_fragile_spec hw).2.2
      exact mem_filter.mpr ⟨f.side_high (mem_filter.mp hw).1,by omega⟩
  have hCard := (card_le_card hSub).trans (odd_canonical_high_cutoff_light_card G f.shape
    (by have hn:=f.n; have hh:=f.h; omega) (by have ht:=f.t; have hh:=f.h; omega) 6)
  rw [card_union_of_disjoint hDis,hFB] at hCard
  exact ⟨hDis,by omega,hLow⟩

theorem terminal_linked_clique {D : Finset V} (hD : D⊆f.terminalRows)
    (hTwo : 2≤D.card) (hC : f.terminalRows.card≤3)
    (hRes : ∀ w∈D, 2≤(cutNbrs G w∩f.exceptional f.large).card)
    {v : V} (hv : v∈f.side (!f.large)) :
    G.IsClique (↑(f.linked f.large v):Set V) := by
  classical
  let A := f.side f.large
  let B := f.baseline (!f.large)
  have hDis : Disjoint B A := by simpa only [Bool.not_not] using f.opposite_disjoint_baseline (!f.large)
  rw [G.isClique_iff]
  intro a ha b hb hne
  change a∈f.linked f.large v at ha
  change b∈f.linked f.large v at hb
  by_contra hn
  obtain ⟨hva,haA,haR,am,ham⟩ := f.linked_spec ha
  obtain ⟨hvb,hbA,hbR,bm,hbm⟩ := f.linked_spec hb
  have hOut {x : V} (hx : x∈A) : x∉B := fun h=>Finset.disjoint_left.mp hDis h hx
  have hNo2 (w : V) (hw : w∈B) (h2 : ((cutNbrs G w)\B).card=2) :
      ¬G.Adj w a ∧ ¬G.Adj w b := by
    by_cases hwS : w∈f.side (!f.large)
    · have hF : w∈f.fragile (!f.large) := mem_filter.mpr ⟨hwS,(f.row_equality (!f.large) hwS).symm ▸ h2⟩
      exact ⟨fun h=>f.no_opposite_fragile_neighbor haA haR hF h,
        fun h=>f.no_opposite_fragile_neighbor hbA hbR hF h⟩
    · obtain ⟨_,rfl⟩ := f.extra_is_p hw hwS
      exact ⟨fun h=>f.no_p_neighbor_of_regular haA haR h.symm,fun h=>f.no_p_neighbor_of_regular hbA hbR h.symm⟩
  have hP := odd_retarget_two_original_blockers_required G B (f.baseline_omit _)
    (by change (f.baseline (!f.large)).card+1=_; rw [f.baseline_card,f.t])
    f.fail (hOut haA) (hOut hbA) hne (f.baseline_high_mem hv) hva hvb
    (hOut (mem_inter.mp ham).2) (hOut (mem_inter.mp hbm).2)
    (fun e=> (mem_cutNbrs.mp (mem_inter.mp ham).1).ne e.symm)
    (fun e=>hn (e ▸ mem_cutNbrs.mp (mem_inter.mp ham).1))
    (fun e=>hn ((e ▸ mem_cutNbrs.mp (mem_inter.mp hbm).1 : G.Adj b a).symm))
    (fun e=> (mem_cutNbrs.mp (mem_inter.mp hbm).1).ne e.symm)
    (mem_cutNbrs.mp (mem_inter.mp ham).1) (mem_cutNbrs.mp (mem_inter.mp hbm).1) hNo2
  have hU : oddPairBlockers G B a b⊆f.terminalRows\D := by
    intro w hw
    obtain ⟨hwB,h3,hadA,hadB⟩ := mem_filter.mp hw
    have hwS : w∈f.side (!f.large) := by
      by_contra hh
      obtain ⟨hj,rfl⟩ := f.extra_is_p hwB hh
      have hp := f.extra_has_row_two hj
      change ((cutNbrs G f.p)\B).card=3 at h3
      change ((cutNbrs G f.p)\B).card=2 at hp
      omega
    have hT : w∈f.terminalRows := mem_filter.mpr ⟨hwS,(f.row_equality (!f.large) hwS).symm ▸ h3⟩
    refine mem_sdiff.mpr ⟨hT,?_⟩
    intro hwD
    have hCap := f.terminal_reserved_regular_neighbor_cap hT (hRes w hwD)
    have hAB : 1<(cutNbrs G w∩(A\f.exceptional f.large)).card := one_lt_card.mpr
      ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr hadA,mem_sdiff.mpr ⟨haA,haR⟩⟩,
      b,mem_inter.mpr ⟨mem_cutNbrs.mpr hadB,mem_sdiff.mpr ⟨hbA,hbR⟩⟩,hne⟩
    change (cutNbrs G w∩(A\f.exceptional f.large)).card≤1 at hCap
    omega
  have hc := card_le_card hU
  rw [card_sdiff_of_subset hD] at hc
  omega

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem oddAOnly_mem_pairs (G : SimpleGraph V) (S E : Finset V) :
    E∈adjacentPairFamily G S ↔ ∃ a∈S,∃ b∈S,a≠b ∧ G.Adj a b ∧ E={a,b} := by
  classical
  constructor
  · intro h
    obtain ⟨hP,hCl⟩ := mem_filter.mp h
    obtain ⟨hSub,hC⟩ := mem_powersetCard.mp hP
    obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp hC
    exact ⟨a,hSub (mem_insert_self _ _),b,hSub (mem_insert_of_mem (mem_singleton_self _)),
      hne,hCl (mem_coe.mpr (mem_insert_self _ _)) (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self _))) hne,rfl⟩
  · rintro ⟨a,ha,b,hb,hne,had,rfl⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by intro w hw; rw [mem_insert,mem_singleton] at hw; exact hw.elim (fun e=>e.symm ▸ ha) (fun e=>e.symm ▸ hb),card_pair hne⟩,by simpa using (fun _ : a≠b => had)⟩

omit [Fintype V] in
theorem oddAOnly_missing_add_edges (G : SimpleGraph V) (K : Finset V) (hK : K.card=6) :
    (oddAOnlyMissing G K).card+(adjacentPairFamily G K).card=15 := by
  classical
  have hSub : adjacentPairFamily G K⊆K.powersetCard 2 := filter_subset _ _
  rw [oddAOnlyMissing,card_sdiff_add_card_eq_card hSub,card_powersetCard,hK]
  decide

namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem terminal_linked_edge_charge {v : V} (hcard : (f.linked f.large v).card≤2) :
    (adjacentPairFamily G (cutNbrs G v∩f.side f.large)).card≤
      (adjacentPairFamily G (f.exceptional f.large)).card+2 := by
  classical
  let S := cutNbrs G v∩f.side f.large
  let K := f.exceptional f.large
  let R := f.linked f.large v
  have hSub : adjacentPairFamily G S⊆adjacentPairFamily G K ∪
      (R.biUnion fun a=> ((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))) := by
    intro T hT
    obtain ⟨a,ha,b,hb,hne,had,rfl⟩ := (oddAOnly_mem_pairs G S T).mp hT
    have hReg {a b : V} (ha : a∈S) (hb : b∈S) (had : G.Adj a b) (hE : a∉K) :
        ({a,b}:Finset V)∈R.biUnion (fun a=>((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))) :=
      mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hE,⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(mem_inter.mp hb).2⟩⟩⟩,
        mem_image.mpr ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(mem_inter.mp hb).2⟩,rfl⟩⟩
    by_cases haK : a∈K
    · by_cases hbK : b∈K
      · exact mem_union_left _ ((oddAOnly_mem_pairs G K _).mpr ⟨a,haK,b,hbK,hne,had,rfl⟩)
      · exact mem_union_right _ (by rw [pair_comm]; exact hReg hb ha had.symm hbK)
    · exact mem_union_right _ (hReg ha hb had haK)
  have hBound : (R.biUnion fun a=> ((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))).card≤R.card := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s:=R) (fun a ha=>card_image_le.trans
      (f.regular_internal_le_one (f.linked_spec ha).2.1 (f.linked_spec ha).2.2.1)))
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (hBound.trans hcard) _))

theorem terminal_linked_clique_edge_charge {v : V} (hcard : (f.linked f.large v).card≤2)
    (hCl : G.IsClique (↑(f.linked f.large v):Set V)) :
    (adjacentPairFamily G (cutNbrs G v∩f.side f.large)).card≤
      (adjacentPairFamily G (f.exceptional f.large)).card+1 := by
  classical
  let S := cutNbrs G v∩f.side f.large
  let K := f.exceptional f.large
  let R := f.linked f.large v
  have hReg {a b : V} (ha : a∈S) (hb : b∈S) (had : G.Adj a b) (hE : a∉K) :
      a∈R := mem_filter.mpr ⟨ha,hE,⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(mem_inter.mp hb).2⟩⟩⟩
  have hOne {a b c : V} (ha : a∈R) (hb : b∈f.side f.large) (hc : c∈f.side f.large)
      (hab : G.Adj a b) (hac : G.Adj a c) : b=c := by
    by_contra hne
    have hT := one_lt_card.mpr ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr hab,hb⟩,
      c,mem_inter.mpr ⟨mem_cutNbrs.mpr hac,hc⟩,hne⟩
    have hLe := f.regular_internal_le_one (f.linked_spec ha).2.1 (f.linked_spec ha).2.2.1
    omega
  by_cases hR : R.card=2
  · obtain ⟨r,s,hrs,hEq⟩ := card_eq_two.mp hR
    have hr : r∈R := hEq ▸ mem_insert_self _ _
    have hs : s∈R := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hAdj : G.Adj r s := hCl (mem_coe.mpr hr) (mem_coe.mpr hs) hrs
    have hPair {a b : V} (ha : a∈R) (hb : b∈f.side f.large) (had : G.Adj a b) :
        ({a,b}:Finset V)={r,s} := by
      rw [hEq,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · rw [hOne hr hb (f.linked_spec hs).2.1 had hAdj]
      · rw [hOne hs hb (f.linked_spec hr).2.1 had hAdj.symm,pair_comm]
    have hSub : adjacentPairFamily G S⊆insert ({r,s}:Finset V) (adjacentPairFamily G K) := by
      intro T ht
      obtain ⟨a,ha,b,hb,hne,had,rfl⟩ := (oddAOnly_mem_pairs G S T).mp ht
      by_cases haK : a∈K
      · by_cases hbK : b∈K
        · exact mem_insert_of_mem ((oddAOnly_mem_pairs G K _).mpr ⟨a,haK,b,hbK,hne,had,rfl⟩)
        · exact mem_insert.mpr (Or.inl (by rw [pair_comm]; exact hPair (hReg hb ha had.symm hbK) (mem_inter.mp ha).2 had.symm))
      · exact mem_insert.mpr (Or.inl (hPair (hReg ha hb had haK) (mem_inter.mp hb).2 had))
    exact (card_le_card hSub).trans (card_insert_le _ _)
  · have hBound : R.card≤1 := by change R.card≤2 at hcard; omega
    have hSub : adjacentPairFamily G S⊆adjacentPairFamily G K ∪
        (R.biUnion fun a=> ((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))) := by
      intro T hT
      obtain ⟨a,ha,b,hb,hne,had,rfl⟩ := (oddAOnly_mem_pairs G S T).mp hT
      have hMark {a b : V} (ha : a∈S) (hb : b∈S) (had : G.Adj a b) (hE : a∉K) :
          ({a,b}:Finset V)∈R.biUnion (fun a=>((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))) :=
        mem_biUnion.mpr ⟨a,hReg ha hb had hE,mem_image.mpr ⟨b,mem_inter.mpr ⟨mem_cutNbrs.mpr had,(mem_inter.mp hb).2⟩,rfl⟩⟩
      by_cases haK : a∈K
      · by_cases hbK : b∈K
        · exact mem_union_left _ ((oddAOnly_mem_pairs G K _).mpr ⟨a,haK,b,hbK,hne,had,rfl⟩)
        · exact mem_union_right _ (by rw [pair_comm]; exact hMark hb ha had.symm hbK)
      · exact mem_union_right _ (hMark ha hb had haK)
    have hB : (R.biUnion fun a=> ((cutNbrs G a∩f.side f.large).image fun b=>({a,b}:Finset V))).card≤R.card := by
      refine card_biUnion_le.trans ?_
      simpa using (sum_le_sum (s:=R) (fun a ha=>card_image_le.trans
        (f.regular_internal_le_one (f.linked_spec ha).2.1 (f.linked_spec ha).2.2.1)))
    exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hB.trans hBound) _))

end OddAOnlyFrame
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace OddAOnlyFrame
variable {G : SimpleGraph V} (f : OddAOnlyFrame G)

theorem terminal_isolate_light {r s : V} (hrs : r≠s)
    (hF : f.fragile (!f.large)={r,s}) (hEB : f.exceptional (!f.large)=∅)
    (hDis : Disjoint (cutNbrs G r∩f.side f.large) (cutNbrs G s∩f.side f.large))
    {v : V} (hv : v∈f.side f.large) (hvK : v∉f.exceptional f.large)
    (hIso : (cutNbrs G v∩f.side f.large).card=0) :
    triangleCount G v≤6 := by
  classical
  let A := f.side f.large
  let B := f.side (!f.large)
  let Y := cutNbrs G v∩B
  have hr : r∈f.fragile (!f.large) := by rw [hF]; simp
  have hs : s∈f.fragile (!f.large) := by rw [hF]; simp
  obtain ⟨a,hma⟩ := f.terminal_small_fragile_has_mate hr
  obtain ⟨b,hmb⟩ := f.terminal_small_fragile_has_mate hs
  have ha := (mem_inter.mp hma).2
  have hb := (mem_inter.mp hmb).2
  have had := mem_cutNbrs.mp (mem_inter.mp hma).1
  have hbd := mem_cutNbrs.mp (mem_inter.mp hmb).1
  have hNo := f.terminal_small_fragile_not_mates hr hs hDis
  have hne : ({r,a}:Finset V)≠{s,b} := by
    intro e
    have h : s∈({r,a}:Finset V) := e.symm ▸ mem_insert_self _ _
    rw [mem_insert,mem_singleton] at h
    exact h.elim (fun he=>hrs he.symm) (fun he=>hNo (he.symm ▸ had : G.Adj r s))
  have hTwo : ({({r,a}:Finset V),{s,b}}:Finset (Finset V)).card=2 := card_pair hne
  have hrB : r∈B := (mem_filter.mp hr).1
  have hsB : s∈B := (mem_filter.mp hs).1
  have hBR (w : V) (hw : w∈B) : (cutNbrs G w∩B).card≤1 :=
    f.regular_internal_le_one hw (by rw [hEB]; exact notMem_empty _)
  have hBE := adjacent_pairs_card_le_half G B hBR
  change (adjacentPairFamily G B).card≤B.card/2 at hBE
  have hBCard : B.card=14 := f.sideB_card
  have hSub : ({({r,a}:Finset V),{s,b}}:Finset (Finset V))⊆adjacentPairFamily G B := by
    intro w hw
    rw [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact (oddAOnly_mem_pairs G B _).mpr ⟨r,hrB,a,ha,had.ne,had,rfl⟩
    · exact (oddAOnly_mem_pairs G B _).mpr ⟨s,hsB,b,hb,hbd.ne,hbd,rfl⟩
  have hY : adjacentPairFamily G Y⊆adjacentPairFamily G B\({{r,a},{s,b}}:Finset (Finset V)) := by
    intro w hw
    obtain ⟨x,hx,y,hy,hxy,hAdj,rfl⟩ := (oddAOnly_mem_pairs G Y w).mp hw
    refine mem_sdiff.mpr ⟨(oddAOnly_mem_pairs G B _).mpr ⟨x,(mem_inter.mp hx).2,y,(mem_inter.mp hy).2,hxy,hAdj,rfl⟩,?_⟩
    intro hh
    rw [mem_insert,mem_singleton] at hh
    have hMembership (z : V) (hz : z∈({x,y}:Finset V)) : z∈Y := by
      rw [mem_insert,mem_singleton] at hz
      exact hz.elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ hy)
    rcases hh with hh|hh
    · exact f.no_opposite_fragile_neighbor hv hvK hr (mem_cutNbrs.mp (mem_inter.mp (hMembership r (hh.symm ▸ mem_insert_self _ _))).1).symm
    · exact f.no_opposite_fragile_neighbor hv hvK hs (mem_cutNbrs.mp (mem_inter.mp (hMembership s (hh.symm ▸ mem_insert_self _ _))).1).symm
  have hE := card_le_card hY
  rw [card_sdiff_of_subset hSub,hTwo] at hE
  have hC := f.regular_triangle_cap f.large hv hvK 0 (by
    intro x hx had
    have hM : x∈cutNbrs G v∩A := mem_inter.mpr ⟨mem_cutNbrs.mpr had,hx⟩
    have he : cutNbrs G v∩A=∅ := card_eq_zero.mp hIso
    rw [he] at hM
    exact (notMem_empty _ hM).elim)
  change triangleCount G v≤(adjacentPairFamily G Y).card+0+1 at hC
  rw [hBCard] at hBE
  omega

end OddAOnlyFrame
end Wowii384b.Kernel

