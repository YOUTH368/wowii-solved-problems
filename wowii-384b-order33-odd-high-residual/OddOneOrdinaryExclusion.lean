import OddOrdinaryTwoFreshBound
import OddTripleCanonicalExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retain one of a two-site marked pair and omit the fragile vertex plus two
new support vertices. Every unmarked old site loses at most one neighbor;
the one old mark gains the retained mark, so it can obstruct only in a
three-neighbor row seeing both support sites. -/
theorem odd_ordinary_three_retain_mark_blocker
    (G : SimpleGraph V) (B : Finset V) (hf : Fails G)
    (hB : B.card+2=((countSet G).card+1)/2)
    {a u v k r : V} (ha : a∉B) (hu : u∉B) (hv : v∉B)
    (hau : a≠u) (hav : a≠v) (huv : u≠v) (hk : k∈B)
    (hkr : G.Adj k r)
    (hClean : ∀ w∈B, 3≤(cutNbrs G w\B).card)
    (hReg : ∀ w∈B, w≠k → w≠r → ¬G.Adj w a ∧ ¬(G.Adj w u ∧ G.Adj w v))
    (hFresh : ∀ w∈({a,u,v}:Finset V),
      2≤(cutNbrs G w\((B\{k})∪({a,u,v}:Finset V))).card) :
    (cutNbrs G r\B).card=3 ∧ G.Adj r u ∧ G.Adj r v := by
  classical
  let R : Finset V := {a,u,v}
  let P := (B\{k})∪R
  have hR : R.card=3 := by simp [R,hau,hav,huv]
  have hDis : Disjoint B R := Finset.disjoint_left.mpr (by
    intro w hw hz
    have he : w=a ∨ w=u ∨ w=v := by simpa [R] using hz
    rcases he with rfl|rfl|rfl
    · exact ha hw
    · exact hu hw
    · exact hv hw)
  have hP : P.card=B.card+2 := by
    change ((B\{k})∪R).card=_
    rw [card_union_of_disjoint (hDis.mono_left sdiff_subset),hR,
      card_sdiff_of_subset (singleton_subset_iff.mpr hk),card_singleton]
    have hpos := card_pos.mpr ⟨k,hk⟩
    omega
  by_contra hNo
  apply hf
  refine ⟨P,?_,(hP.trans hB).ge⟩
  intro w hw
  have hCount : 2≤(cutNbrs G w\P).card := by
    rcases mem_union.mp hw with hwB|hwR
    · let N := cutNbrs G w\B
      have hOld : 3≤N.card := hClean w (mem_sdiff.mp hwB).1
      have hN : N\R⊆cutNbrs G w\P := by
        intro z hz
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hz).1).1,?_⟩
        intro hzP
        exact (mem_union.mp hzP).elim
          (fun h=>(mem_sdiff.mp (mem_sdiff.mp hz).1).2 (mem_sdiff.mp h).1)
          (mem_sdiff.mp hz).2
      have hNcount := card_le_card hN
      have hEq := card_sdiff_add_card_inter N R
      have hLose : (N∩R).card≤3 := (card_le_card inter_subset_right).trans_eq hR
      have hMiss (z : V) (hz : z∈R) (hna : ¬G.Adj w z) : N∩R⊆R.erase z := by
        intro b hb
        refine mem_erase.mpr ⟨?_,(mem_inter.mp hb).2⟩
        intro e
        exact hna (e ▸ mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hb).1).1)
      by_cases hwR : w=r
      · subst w
        have hkOut : k∈cutNbrs G r\P := by
          have hkR : k∉R := fun h=>Finset.disjoint_left.mp hDis hk h
          exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hkr.symm,by simp [P,hkR]⟩
        have hkN : k∉N\R := fun h=>(mem_sdiff.mp (mem_sdiff.mp h).1).2 hk
        have hRaise : (N\R).card+1≤(cutNbrs G r\P).card := by
          have hh := card_le_card (insert_subset hkOut hN)
          rwa [card_insert_of_notMem hkN] at hh
        by_cases h3 : N.card=3
        · have hx : ¬G.Adj r u ∨ ¬G.Adj r v := not_and_or.mp (fun hh=>hNo ⟨h3,hh⟩)
          have h2 : (N∩R).card≤2 := by
            rcases hx with hx|hx
            · have huR : u∈R := by simp [R]
              have hh := card_le_card (hMiss u huR hx)
              rwa [card_erase_of_mem huR,hR] at hh
            · have hvR : v∈R := by simp [R]
              have hh := card_le_card (hMiss v hvR hx)
              rwa [card_erase_of_mem hvR,hR] at hh
          omega
        · omega
      · have hwK : w≠k := fun e=>(mem_sdiff.mp hwB).2 (mem_singleton.mpr e)
        obtain ⟨hna,huv⟩ := hReg w (mem_sdiff.mp hwB).1 hwK hwR
        have hnot : ¬G.Adj w u ∨ ¬G.Adj w v := not_and_or.mp huv
        have hAtMost : (N∩R).card≤1 := by
          rcases hnot with hnu|hnv
          · apply (card_le_card (show N∩R⊆{v} from ?_)).trans_eq (card_singleton v)
            intro z hz
            have had := mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hz).1).1
            have hzR : z=a ∨ z=u ∨ z=v := by simpa [R] using (mem_inter.mp hz).2
            exact mem_singleton.mpr (hzR.resolve_left (fun e=>hna (e ▸ had)) |>.resolve_left
              (fun e=>hnu (e ▸ had)))
          · apply (card_le_card (show N∩R⊆{u} from ?_)).trans_eq (card_singleton u)
            intro z hz
            have had := mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp hz).1).1
            have hzR : z=a ∨ z=u ∨ z=v := by simpa [R] using (mem_inter.mp hz).2
            exact mem_singleton.mpr (hzR.resolve_left (fun e=>hna (e ▸ had)) |>.resolve_right
              (fun e=>hnv (e ▸ had)))
        omega
    · exact hFresh w hwR
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1<(cutNbrs G w\P).card)
  exact ⟨x,y,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2,hxy,
    mem_cutNbrs.mp (mem_sdiff.mp hx).1,mem_cutNbrs.mp (mem_sdiff.mp hy).1⟩

#print axioms odd_ordinary_three_retain_mark_blocker

/-- The two standard A-omission exchanges for regular B sites, with the
exceptional sites named explicitly. The hypotheses do not exclude fragile A
vertices. -/
theorem odd_split_supports_regular_small_restrictions
    (G : SimpleGraph V) (A B K : Finset V) (hAB : Disjoint A B)
    (hA : CanOmit G A) (hF : Fails G)
    (hAs : A.card+1=((countSet G).card+1)/2)
    (x y l : Fin 3→V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hl : Function.Injective l)
    (hxA : ∀ i,x i∈A) (hyB : ∀ i,y i∈B)
    (hlA : ∀ i,l i∉A) (hlB : ∀ i,l i∉B)
    (hL : ∀ i,cutNbrs G (l i)={x i,y i})
    (hReg : ∀ b∈B\K, ∀ w∈A, G.Adj w b → 3≤(cutNbrs G w\A).card) :
    (∀ (i : Fin 3) (b v : V), b∈B\K → v∈B → G.Adj b (x i) → ¬G.Adj b v) ∧
    (∀ (b : V), b∈B\K → ∀ i j : Fin 3, i≠j → G.Adj b (x i) → ¬G.Adj b (x j)) := by
  have hBA (b : V) (hb : b∈B) : b∉A := fun h=>Finset.disjoint_left.mp hAB h hb
  have hNL (b : V) (hb : b∈B) (i : Fin 3) : b≠l i := fun e=>hlB i (e ▸ hb)
  have hYl (i : Fin 3) : G.Adj (y i) (l i) :=
    (mem_cutNbrs.mp (by simp [hL i])).symm
  have hNoOther (i j : Fin 3) (hij : i≠j) (hj : y j∈B\K) (h : G.Adj (y j) (x i)) : False :=
    odd_single_split_retain_failure G A hA hF hAs (hxA i) (hBA _ (hyB i)) (hlA i)
      (hBA _ (hyB j)) (hlA j) (fun e=>hij (hy e.symm))
      (hNL _ (hyB j) i) (hNL _ (hyB i) i) (hNL _ (hyB j) j).symm
      (fun e=>hij (hl e.symm)) (hL i) h (hYl j) (hReg _ hj)
  constructor
  · intro i b v hb hv hbx hbv
    have hbB := (mem_sdiff.mp hb).1
    by_cases hby : b=y i
    · subst b
      exact odd_regular_add_one_failure G A hA hF hAs (hBA _ hbB) (hBA _ hv) (hlA i)
        hbv.ne.symm (hNL _ hbB i).symm (hNL _ hv i) hbv (hYl i) (hReg _ hb)
    · exact odd_single_split_retain_failure G A hA hF hAs (hxA i) (hBA _ (hyB i))
        (hlA i) (hBA _ hbB) (hBA _ hv) hby (hNL _ hbB i) (hNL _ (hyB i) i)
        hbv.ne.symm (hNL _ hv i) (hL i) hbx hbv (hReg _ hb)
  · intro b hb i j hij hbi hbj
    have hbB := (mem_sdiff.mp hb).1
    by_cases hE : b=y i
    · subst b
      exact hNoOther j i hij.symm hb hbj
    by_cases hE' : b=y j
    · subst b
      exact hNoOther i j hij hb hbi
    have hyi : y i∉({b,l i,l j}:Finset V) := by
      simp [Ne.symm hE,hNL _ (hyB i) i,hNL _ (hyB i) j]
    have hyj : y j∉({b,l i,l j}:Finset V) := by
      simp [Ne.symm hE',hNL _ (hyB j) i,hNL _ (hyB j) j]
    exact odd_split_supports_no_common_regular G A hA hF hAs (hxA i) (hxA j)
      (fun e=>hij (hx e)) (hBA _ (hyB i)) (hBA _ (hyB j)) (hlA i) (hlA j)
      (fun e=>hij (hl e)) (hBA _ hbB) (hNL _ hbB i) (hNL _ hbB j) hyi hyj
      (hL i) (hL j) hbi hbj (hReg _ hb)

#print axioms odd_split_supports_regular_small_restrictions

/-- A support with at most one internal A-neighbor has only one low triangle,
B-only triangles on its marked B-neighborhood, and mixed triangles through
marks, provided that internal mate is another split support. -/
theorem odd_support_sparse_triangle_cap
    (G : SimpleGraph V) (A B K L : Finset V) (x : V) (hAB : Disjoint A B)
    (hCover : cutNbrs G x⊆(A∪B)∪L)
    (hBudget : ∑ l∈L,((cutNbrs G l).card-1)≤1)
    (hA1 : (cutNbrs G x∩A).card≤1)
    (hIso : ∀ b∈B\K, G.Adj x b → ∀ v∈B, ¬G.Adj b v)
    (hCommon : ∀ b∈B\K, G.Adj x b → ∀ v∈cutNbrs G x∩A, ¬G.Adj v b) :
    triangleCount G x ≤ (oddEdgePairs G (cutNbrs G x∩K)).card+
      (∑ v∈cutNbrs G x∩A,(cutNbrs G v∩(cutNbrs G x∩K)).card)+1 := by
  classical
  let X := cutNbrs G x∩A
  let Y := cutNbrs G x∩B
  let W := cutNbrs G x∩K
  have hXY : Disjoint X Y := hAB.mono inter_subset_right inter_subset_right
  have hC : cutNbrs G x⊆(X∪Y)∪L := by
    intro v hv
    rcases mem_union.mp (hCover hv) with hab|hl
    · rcases mem_union.mp hab with ha|hb
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,ha⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,hb⟩))
    · exact mem_union_right _ hl
  have hCap := odd_triangle_count_high_partition_cap G x X Y L hXY hC hBudget
  have hX0 : (oddEdgePairs G X).card=0 := by
    apply Nat.eq_zero_of_le_zero
    exact (odd_edgePairs_card_le_choose G X).trans_eq (Nat.choose_eq_zero_of_lt (by
      change X.card≤1 at hA1
      omega))
  have hYS : oddEdgePairs G Y⊆oddEdgePairs G W := by
    intro p hp
    obtain ⟨u,v,hu,hv,had,rfl⟩ := (odd_mem_edgePairs G Y p).mp hp
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    have huK : u∈K := by
      by_contra h
      exact hIso u (mem_sdiff.mpr ⟨hu'.2,h⟩) (mem_cutNbrs.mp hu'.1) v hv'.2 had
    have hvK : v∈K := by
      by_contra h
      exact hIso v (mem_sdiff.mpr ⟨hv'.2,h⟩) (mem_cutNbrs.mp hv'.1) u hu'.2 had.symm
    exact (odd_mem_edgePairs G W _).mpr
      ⟨u,v,mem_inter.mpr ⟨hu'.1,huK⟩,mem_inter.mpr ⟨hv'.1,hvK⟩,had,rfl⟩
  have hMixed : ∑ v∈X,(cutNbrs G v∩Y).card≤∑ v∈X,(cutNbrs G v∩W).card := by
    apply sum_le_sum
    intro v hv
    apply card_le_card
    intro b hb
    obtain ⟨hbv,hby⟩ := mem_inter.mp hb
    obtain ⟨hbx,hbB⟩ := mem_inter.mp hby
    have hbK : b∈K := by
      by_contra h
      exact hCommon b (mem_sdiff.mpr ⟨hbB,h⟩) (mem_cutNbrs.mp hbx)
        v hv (mem_cutNbrs.mp hbv)
    exact mem_inter.mpr ⟨hbv,mem_inter.mpr ⟨hbx,hbK⟩⟩
  have hEY := card_le_card hYS
  rw [hX0] at hCap
  change triangleCount G x≤(oddEdgePairs G W).card+
    (∑ v∈X,(cutNbrs G v∩W).card)+1
  omega

#print axioms odd_support_sparse_triangle_cap
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset
variable {V : Type*} [DecidableEq V]

/-- The complete finite support-case logic for a single ordinary fragile.
The hypotheses separate the local triangle calculations, the older pair
blocker, and the retained-mark three-entrant blocker. -/
theorem odd_one_ordinary_support_profile_core
    (x : Fin 3→V) (mx : Fin 3→Finset V) (s : V) (ta : ℕ) (tx : Fin 3→ℕ)
    (cross : Fin 3→Bool→Prop) (sCross rowThree : Bool→Prop) (edgeK : Prop)
    (hx : Function.Injective x)
    (hsymm : ∀ i j,x j∈mx i ↔ x i∈mx j)
    (hsEmpty : ∀ i,x i=s → (mx i).Nonempty)
    (hta : 2≤ta ∧ ta≤3) (htx : ∀ i,2≤tx i)
    (htinj : Function.Injective tx) (hDiff : ∀ i,tx i≠ta)
    (htaEdge : ¬edgeK → ta=2) (hsSome : ∃ b,sCross b) (hsBoth : ta=3 → ∀ b,sCross b)
    (hIso : ∀ i,mx i=∅ → edgeK ∧ tx i=2 ∧ ∀ b,cross i b)
    (hSoleUnique : ∀ i j,mx i={x j} → ∀ b, ¬cross i (!b) →
      tx i=2 ∧ cross i b ∧ cross j b)
    (hSoleNonedge : ¬edgeK → ∀ i j,mx i={x j} → 3≤tx i →
      ∀ b,cross i b ∧ cross j b)
    (hPair : ∀ i j, i≠j → ((mx i).erase (x j)).Nonempty → ((mx j).erase (x i)).Nonempty →
      ∃ b,rowThree b ∧ cross i b ∧ cross j b)
    (hCap : ∀ b,rowThree b → cross 0 b → cross 1 b → cross 2 b → False)
    (hSMark : ∀ i j b,i≠j → x i≠s → x j≠s → sCross b →
      rowThree b → cross i b → cross j b → False)
    (hSwap : edgeK → ∀ i j b,i≠j → x i≠s → x j≠s →
      (((mx i).erase (x j)).Nonempty ∨ cross i b) →
      (((mx j).erase (x i)).Nonempty ∨ cross j b) →
      rowThree (!b) ∧ cross i (!b) ∧ cross j (!b)) :
    False := by
  classical
  let E := fun (i j : Fin 3)=>((mx i).erase (x j)).Nonempty
  have hBoth (i j : Fin 3) (hi : (mx i).Nonempty) (hj : (mx j).Nonempty)
      (hn : x j∉mx i) : E i j ∧ E j i := by
    constructor
    · obtain ⟨a,ha⟩ := hi
      exact ⟨a,mem_erase.mpr ⟨fun e=>hn (e ▸ ha),ha⟩⟩
    · obtain ⟨a,ha⟩ := hj
      have hn' := fun h=>(hn ((hsymm i j).mpr h))
      exact ⟨a,mem_erase.mpr ⟨fun e=>hn' (e ▸ ha),ha⟩⟩
  have hSomePair (h : ∀ i,(mx i).Nonempty) : ∃ i j, i≠j ∧ E i j ∧ E j i := by
    by_cases h01 : x 1∈mx 0
    · by_cases h02 : x 2∈mx 0
      · by_cases h12 : x 2∈mx 1
        · have e₁ : x 2≠x 1 := fun e=>(by decide : (2:Fin 3)≠1) (hx e)
          have e₂ : x 2≠x 0 := fun e=>(by decide : (2:Fin 3)≠0) (hx e)
          exact ⟨0,1,by decide,⟨x 2,mem_erase.mpr ⟨e₁,h02⟩⟩,
            ⟨x 2,mem_erase.mpr ⟨e₂,h12⟩⟩⟩
        · exact ⟨1,2,by decide,hBoth 1 2 (h 1) (h 2) h12⟩
      · exact ⟨0,2,by decide,hBoth 0 2 (h 0) (h 2) h02⟩
    · exact ⟨0,1,by decide,hBoth 0 1 (h 0) (h 1) h01⟩
  have hSoleFrom (i j : Fin 3) (hi : (mx i).Nonempty) (he : ¬E i j) : mx i={x j} := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact mem_singleton.mpr (by
        by_contra h
        exact he ⟨w,mem_erase.mpr ⟨h,hw⟩⟩)
    · simpa only [card_singleton] using (Nat.succ_le_of_lt (card_pos.mpr hi))
  have hThird (i j : Fin 3) (hne : i≠j) : ∃ t : Fin 3,t≠i ∧ t≠j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have hCapAny (b : Bool) (i j t : Fin 3) (hij : i≠j) (hit : i≠t) (hjt : j≠t)
      (hr : rowThree b) (hi : cross i b) (hj : cross j b) (ht : cross t b) : False := by
    fin_cases i <;> fin_cases j <;> fin_cases t <;> first | contradiction | exact hCap b hr (by assumption) (by assumption) (by assumption)
  have hBadPair : ∃ i j,i≠j ∧ (¬E i j ∨ ¬E j i) := by
    by_contra hn
    have hAll (i j : Fin 3) (hne : i≠j) : E i j ∧ E j i := by
      constructor
      · by_contra h
        exact hn ⟨i,j,hne,Or.inl h⟩
      · by_contra h
        exact hn ⟨i,j,hne,Or.inr h⟩
    obtain ⟨b01,hr01,h0a,h1a⟩ := hPair 0 1 (by decide) (hAll 0 1 (by decide)).1
      (hAll 0 1 (by decide)).2
    obtain ⟨b02,hr02,h0b,h2b⟩ := hPair 0 2 (by decide) (hAll 0 2 (by decide)).1
      (hAll 0 2 (by decide)).2
    obtain ⟨b12,hr12,h1c,h2c⟩ := hPair 1 2 (by decide) (hAll 1 2 (by decide)).1
      (hAll 1 2 (by decide)).2
    have h01_02 : b01≠b02 := fun e=>hCap b01 hr01 h0a h1a (e ▸ h2b)
    have h01_12 : b01≠b12 := fun e=>hCap b01 hr01 h0a h1a (e ▸ h2c)
    have h02_12 : b02≠b12 := fun e=>hCap b02 hr02 h0b (e ▸ h1c) h2b
    cases b01 <;> cases b02 <;> cases b12 <;> contradiction
  have hEdgeSwap (he : edgeK) (i j : Fin 3) (b : Bool) (hij : i≠j)
      (his : x i≠s) (hjs : x j≠s) (hi : E i j ∨ cross i b)
      (hj : E j i ∨ cross j b) (hs : sCross (!b)) : False := by
    obtain ⟨hr,hi',hj'⟩ := hSwap he i j b hij his hjs hi hj
    exact hSMark i j (!b) hij his hjs hs hr hi' hj'
  by_cases hEdge : edgeK
  · by_cases hIs : ∃ i,mx i=∅
    · obtain ⟨i,hi⟩ := hIs
      obtain ⟨_,hti,hci⟩ := hIso i hi
      have h3 : ta=3 := by have he := hDiff i; omega
      have hiS : x i≠s := fun e=>by have h := hsEmpty i e; rw [hi] at h; exact not_nonempty_empty h
      have hTwo : ∃ j d : Fin 3,j≠i ∧ d≠i ∧ j≠d := by
        fin_cases i <;> decide
      obtain ⟨j,d,hji,hdi,hjd⟩ := hTwo
      have hUse : ∃ j : Fin 3, j≠i ∧ x j≠s := by
        by_cases hjs : x j=s
        · exact ⟨d,hdi,fun hds=>hjd (hx (hjs.trans hds.symm))⟩
        · exact ⟨j,hji,hjs⟩
      obtain ⟨j,hji,hjs⟩ := hUse
      have hj : (mx j).Nonempty := by
        by_contra h
        have hj := not_nonempty_iff_eq_empty.mp h
        exact hji (htinj ((hIso j hj).2.1.trans hti.symm))
      have hjiE : E j i := by
        obtain ⟨v,hv⟩ := hj
        exact ⟨v,mem_erase.mpr ⟨fun e=>by have h := (hsymm i j).mpr (e ▸ hv); simp [hi] at h,hv⟩⟩
      exact hEdgeSwap hEdge i j false hji.symm hiS hjs (Or.inr (hci false)) (Or.inl hjiE) (hsBoth h3 true)
    · have hLink (i : Fin 3) : (mx i).Nonempty := by
        by_contra h
        exact hIs ⟨i,not_nonempty_iff_eq_empty.mp h⟩
      obtain ⟨b,hb⟩ := hsSome
      by_cases hS : ∃ i,x i=s
      · obtain ⟨i,hi⟩ := hS
        have hTwo : ∃ j d : Fin 3,j≠i ∧ d≠i ∧ j≠d := by
          fin_cases i <;> decide
        obtain ⟨j,d,hji,hdi,hjd⟩ := hTwo
        have hjs : x j≠s := fun e=>hji (hx (e.trans hi.symm))
        have hds : x d≠s := fun e=>hdi (hx (e.trans hi.symm))
        by_cases hn : (¬E j d ∧ ∃ k,¬cross j (!k)) ∨ (¬E d j ∧ ∃ k,¬cross d (!k))
        · rcases hn with ⟨he,k,hk⟩|⟨he,k,hk⟩
          · obtain ⟨ht,hj,hD⟩ := hSoleUnique j d (hSoleFrom j d (hLink j) he) k hk
            have h3 : ta=3 := by have h := hDiff j; omega
            exact hEdgeSwap hEdge j d k hjd hjs hds (Or.inr hj) (Or.inr hD) (hsBoth h3 (!k))
          · obtain ⟨ht,hD,hj⟩ := hSoleUnique d j (hSoleFrom d j (hLink d) he) k hk
            have h3 : ta=3 := by have h := hDiff d; omega
            exact hEdgeSwap hEdge j d k hjd hjs hds (Or.inr hj) (Or.inr hD) (hsBoth h3 (!k))
        · have hj : E j d ∨ cross j (!b) := by
            by_contra hh
            have h := not_or.mp hh
            exact hn (Or.inl ⟨h.1,b,h.2⟩)
          have hD : E d j ∨ cross d (!b) := by
            by_contra hh
            have h := not_or.mp hh
            exact hn (Or.inr ⟨h.1,b,h.2⟩)
          exact hEdgeSwap hEdge j d (!b) hjd hjs hds hj hD (by simpa using hb)
      · obtain ⟨i,j,hij,hi,hj⟩ := hSomePair hLink
        exact hEdgeSwap hEdge i j (!b) hij (fun h=>hS ⟨i,h⟩) (fun h=>hS ⟨j,h⟩)
          (Or.inl hi) (Or.inl hj) (by simpa using hb)
  · have hLink (i : Fin 3) : (mx i).Nonempty := by
      by_contra h
      exact hEdge (hIso i (not_nonempty_iff_eq_empty.mp h)).1
    have hNoSole (i j : Fin 3) (hij : i≠j) (he : ¬E i j) : False := by
      have hi := hSoleFrom i j (hLink i) he
      have h3 : 3≤tx i := by have h := hDiff i; have h' := htx i; have ha := htaEdge hEdge; omega
      have hSee := hSoleNonedge hEdge i j hi h3
      obtain ⟨t,hti,htj⟩ := hThird i j hij
      have hNo : x t∉mx i := by
        rw [hi,mem_singleton]
        exact fun e=>htj (hx e)
      obtain ⟨hi',ht'⟩ := hBoth i t (hLink i) (hLink t) hNo
      obtain ⟨b,hr,hb,hT⟩ := hPair i t hti.symm hi' ht'
      exact hCapAny b i j t hij hti.symm htj.symm hr hb (hSee b).2 hT
    obtain ⟨i,j,hij,hi⟩ := hBadPair
    exact hi.elim (hNoSole i j hij) (hNoSole j i hij.symm)

#print axioms odd_one_ordinary_support_profile_core
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem oneOrd_two_outside (G : SimpleGraph V) (A : Finset V)
    (hA : CanOmit G A) {w : V} (hw : w∈A) : 2≤(cutNbrs G w\A).card := by
  obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hA w hw
  exact one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
    b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩

private theorem oneOrd_has_two (G : SimpleGraph V) (A : Finset V) (w : V)
    {a b : V} (ha : a∉A) (hb : b∉A) (hab : a≠b) (hwa : G.Adj w a) (hwb : G.Adj w b) :
    2≤(cutNbrs G w\A).card :=
  one_lt_card.mpr ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
    b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩

/-- The complete single-ordinary-fragile profile is impossible in the actual
canonical order-33 (31,29) residual. -/
theorem odd_order33_t31_h29_one_ordinary_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (a : V) (hFA : oddEffectiveFragile G c q={a})
    (hFB : oddEffectiveFragile G c (!q)=∅) (hDa : (cutNbrs G a).card=3) :
    False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let H := highVertices G
  have hAB := highSides_disjoint G c q
  have hABH : A∪B=H := highSides_union G c q
  have hAC : A.card=15 := hA
  have hBC : B.card=14 := by
    have he := highSide_card_add G c q
    change A.card+B.card=_ at he
    omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hAO := highSide_omit G c hMax q
  have hBO := highSide_omit G c hMax (!q)
  have hFB3 (w : V) (hw : w∈B) : 3≤(cutNbrs G w\B).card := by
    have h2 := oneOrd_two_outside G B hBO hw
    by_contra h
    have hE : w∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\B).card=2
      omega⟩
    simp [hFB] at hE
  have hFA3 (w : V) (hw : w∈A) (hne : w≠a) : 3≤(cutNbrs G w\A).card := by
    have h2 := oneOrd_two_outside G A hAO hw
    by_contra h
    have hE : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\A).card=2
      omega⟩
    exact hne (mem_singleton.mp (hFA ▸ hE))
  have haF : a∈oddEffectiveFragile G c q := hFA.symm ▸ mem_singleton_self a
  obtain ⟨haA,haOut⟩ := mem_filter.mp haF
  change a∈A at haA
  change (cutNbrs G a\A).card=2 at haOut
  have haH : a∈H := (highSide_mem.mp haA).1
  obtain ⟨_,hCounts,hCountInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  obtain ⟨x,y,l,hl,hi,hx,hy,hxA,hyB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨⟨z,p,hZ,hCover⟩,hLowBudget⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q x y l hx hy hl hxA hyB hL
  have hxl (i : Fin 3) : G.Adj (x i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
  have hxH (i : Fin 3) : x i∈H := (highSide_mem.mp (hxA i)).1
  have hyH (i : Fin 3) : y i∈H := (highSide_mem.mp (hyB i)).1
  have hl2 (i : Fin 3) : l i∈lowTwo G := hi ▸ mem_image_of_mem l (mem_univ i)
  have hlA (i : Fin 3) : l i∉A := by
    intro h
    have h1 := mem_lowTwo.mp (hl2 i)
    have h2 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hlB (i : Fin 3) : l i∉B := by
    intro h
    have h1 := mem_lowTwo.mp (hl2 i)
    have h2 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hcNe (i : Fin 3) : c (x i)≠c (y i) := by
    rw [(highSide_mem.mp (hxA i)).2,(highSide_mem.mp (hyB i)).2]
    cases q <;> decide
  have haLow (i : Fin 3) : ¬G.Adj (l i) a := by
    intro had
    have hp := lowTwo_support_effective_outside_at_least_three G c hMax
      (hl2 i) haH (hL i) (hcNe i) had
    rw [(highSide_mem.mp haA).2] at hp
    change 3≤(cutNbrs G a\A).card at hp
    omega
  have hax (i : Fin 3) : a≠x i := fun e=>haLow i (e ▸ (hxl i).symm)
  have haz : ¬G.Adj a z := by
    intro had
    have he := triangle_count_le_of_low_neighbors G a {z} (singleton_subset_iff.mpr (mem_cutNbrs.mpr had))
    rw [hDa,sum_singleton,hZ,card_singleton,card_singleton] at he
    change triangleCount G a≤1 at he
    have haC := hCounts a haH
    omega
  have hNa : cutNbrs G a⊆H := by
    intro w hw
    rcases hCover w with hh|⟨i,rfl⟩|rfl
    · exact hh
    · exact (haLow i (mem_cutNbrs.mp hw).symm).elim
    · exact (haz (mem_cutNbrs.mp hw)).elim
  have haIn : (cutNbrs G a∩A).card=1 := by
    have h := card_sdiff_add_card_inter (cutNbrs G a) A
    omega
  obtain ⟨s,hsEq⟩ := card_eq_one.mp haIn
  obtain ⟨k,r,hkr,hKEq⟩ := card_eq_two.mp haOut
  let K : Finset V := {k,r}
  have hKa : cutNbrs G a\A=K := hKEq
  have hKS : K⊆B := by
    intro w hw
    have hw' := mem_sdiff.mp (hKa.symm ▸ hw)
    exact (mem_union.mp (hABH.symm ▸ hNa hw'.1)).resolve_left hw'.2
  have hkK : k∈K := by simp [K]
  have hrK : r∈K := by simp [K]
  have hkB := hKS hkK
  have hrB := hKS hrK
  have hsN : s∈cutNbrs G a∩A := hsEq.symm ▸ mem_singleton_self s
  obtain ⟨hasN,hsA⟩ := mem_inter.mp hsN
  have hsK : Disjoint ({s}:Finset V) K := by
    apply Finset.disjoint_left.mpr
    intro w hw hwK
    exact Finset.disjoint_left.mp hAB (mem_singleton.mp hw ▸ hsA) (hKS hwK)
  have hNaDecomp : cutNbrs G a=({s}:Finset V)∪K := by
    rw [←hsEq,←hKa,union_comm,sdiff_union_inter]
  let mark := fun b : Bool=>if b then r else k
  have hmPair (b : Bool) : K={mark b,mark (!b)} := by
    cases b <;> simp [K,mark,Finset.pair_comm]
  have hmK (b : Bool) : mark b∈K := by rw [hmPair b]; simp
  have hmB (b : Bool) : mark b∈B := hKS (hmK b)
  have hmN (b : Bool) : G.Adj a (mark b) := mem_cutNbrs.mp
    ((mem_sdiff.mp (hKa.symm ▸ hmK b)).1)
  have hmNe (b : Bool) : mark b≠mark (!b) := by
    cases b <;> simp [mark,hkr,hkr.symm]
  have hmRel (b : Bool) (h : G.Adj k r) : G.Adj (mark b) (mark (!b)) := by
    cases b
    · exact h
    · exact h.symm
  have hReg (b : V) (hb : b∈B\K) : ∀ w∈A,G.Adj w b→3≤(cutNbrs G w\A).card := by
    intro w hw had
    apply hFA3 w hw
    intro e
    subst w
    exact (mem_sdiff.mp hb).2 (hKa ▸ mem_sdiff.mpr
      ⟨mem_cutNbrs.mpr had,fun h=>Finset.disjoint_left.mp hAB h (mem_sdiff.mp hb).1⟩)
  obtain ⟨hIsoReg,hNoCommon⟩ :=
    odd_split_supports_regular_small_restrictions G A B K hAB hAO hF hAs
      x y l hx hy hl hxA hyB hlA hlB hL hReg
  let mx := fun i : Fin 3=>cutNbrs G (x i)∩A
  let cross := fun (i : Fin 3) (b : Bool)=>G.Adj (x i) (mark b)
  let sCross := fun b : Bool=>G.Adj s (mark b)
  let rowThree := fun b : Bool=>(cutNbrs G (mark b)\B).card=3
  have haFormula : triangleCount G a=
      (if G.Adj k r then 1 else 0)+(cutNbrs G s∩K).card := by
    rw [odd_triangleCount_eq_edgePairs,hNaDecomp,odd_edgePairs_card_union G _ _ hsK,
      odd_two_vertex_edgePairs_card G (hab:=hkr)]
    have hSingle : (oddEdgePairs G ({s}:Finset V)).card=0 := by
      apply Nat.eq_zero_of_le_zero
      exact (odd_edgePairs_card_le_choose G _).trans_eq (by simp)
    simp [hSingle]
  have haChoose : triangleCount G a≤3 := by
    have h := triangleCount_le_choose_cutNbrs G a
    rw [hDa] at h
    exact h
  have hscSome : ∃ b,sCross b := by
    have hca := hCounts a haH
    by_contra h
    have hN : cutNbrs G s∩K=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hwN := mem_cutNbrs.mp (mem_inter.mp hw).1
      have hwK : w=k ∨ w=r := by simpa [K] using (mem_inter.mp hw).2
      rcases hwK with rfl|rfl
      · exact h ⟨false,hwN⟩
      · exact h ⟨true,hwN⟩
    rw [haFormula,hN,card_empty] at hca
    split at hca <;> omega
  have hKCard : K.card=2 := by simp [K,hkr]
  have hScBoth (h3 : triangleCount G a=3) (b : Bool) : sCross b := by
    have hUpper := card_le_card (inter_subset_right : cutNbrs G s∩K⊆K)
    rw [hKCard] at hUpper
    have hBnd : (cutNbrs G s∩K).card=2 := by
      rw [haFormula] at h3
      split at h3 <;> omega
    have hSubEq := eq_of_subset_of_card_le (inter_subset_right : cutNbrs G s∩K⊆K)
      (by rw [hKCard,hBnd])
    exact mem_cutNbrs.mp (mem_inter.mp (hSubEq.symm ▸ hmK b)).1
  have ha2 (hN : ¬G.Adj k r) : triangleCount G a=2 := by
    have hUpper := card_le_card (inter_subset_right : cutNbrs G s∩K⊆K)
    rw [hKCard] at hUpper
    have hca := hCounts a haH
    rw [haFormula,if_neg hN,zero_add] at hca ⊢
    omega
  have hSCount (i : Fin 3) (hi : (mx i).card≤1)
      (hj : ∀ w∈mx i, ∃ j : Fin 3,j≠i ∧ w=x j) :
      triangleCount G (x i)≤(oddEdgePairs G (cutNbrs G (x i)∩K)).card+
      (∑ v∈mx i,(cutNbrs G v∩(cutNbrs G (x i)∩K)).card)+1 := by
    let L := cutNbrs G (x i)\H
    apply odd_support_sparse_triangle_cap G A B K L (x i) hAB
    · intro w hw
      by_cases hh : w∈H
      · exact mem_union_left _ (hABH.symm ▸ hh)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hh⟩)
    · exact hLowBudget _ (hxH i)
    · exact hi
    · intro b hb hab v hv
      exact hIsoReg i b v hb hv hab.symm
    · intro b hb hab v hv
      obtain ⟨j,hji,rfl⟩ := hj v hv
      exact fun hjb=>hNoCommon b hb i j hji.symm hab.symm hjb.symm
  have hOddZero {W : Finset V} (hX : W⊆K) (hnE : ¬G.Adj k r) :
      (oddEdgePairs G W).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨u,v,hu,hv,had,_⟩ := (odd_mem_edgePairs G W Q).mp hQ
    have uK : u=k ∨ u=r := by simpa [K] using (hX hu)
    have vK : v=k ∨ v=r := by simpa [K] using (hX hv)
    rcases uK with rfl|rfl <;> rcases vK with rfl|rfl
    · exact had.ne rfl
    · exact hnE had
    · exact hnE had.symm
    · exact had.ne rfl
  have hWOne (i : Fin 3) (b : Bool) (hnB : ¬cross i (!b)) :
      (cutNbrs G (x i)∩K)⊆{mark b} := by
    intro w hw
    have hwK := (mem_inter.mp hw).2
    rw [hmPair b,mem_insert,mem_singleton] at hwK
    have hAdj := mem_cutNbrs.mp (mem_inter.mp hw).1
    exact mem_singleton.mpr (hwK.resolve_right (fun e=>hnB (by
      change G.Adj (x i) (mark (!b))
      rwa [←e])))
  have hIsolated (i : Fin 3) (hi : mx i=∅) :
      G.Adj k r ∧ triangleCount G (x i)=2 ∧ ∀ b,cross i b := by
    have hc := hSCount i (by simp [hi]) (by simp [hi])
    simp only [hi,sum_empty,add_zero] at hc
    have hlo := hCounts _ (hxH i)
    have hBnd : (oddEdgePairs G (cutNbrs G (x i)∩K)).card≤1 :=
      (odd_edgePairs_card_le_choose G _).trans
        ((Nat.choose_le_choose 2 ((card_le_card inter_subset_right).trans_eq hKCard)).trans_eq (by decide))
    refine ⟨?_,by omega,?_⟩
    · by_contra hnE
      rw [hOddZero inter_subset_right hnE] at hc
      omega
    · intro b
      by_contra hmiss
      have hW := hWOne i (!b) (by simpa using hmiss)
      have hE1 := (odd_edgePairs_card_le_choose G (cutNbrs G (x i)∩K)).trans
        (Nat.choose_le_choose 2 ((card_le_card hW).trans_eq (card_singleton _)))
      have he : (1:ℕ).choose 2=0 := by decide
      rw [he] at hE1
      omega
  have hScPair (i j : Fin 3) (he : mx i={x j}) :
      triangleCount G (x i) ≤ (oddEdgePairs G (cutNbrs G (x i)∩K)).card+
        (cutNbrs G (x j)∩(cutNbrs G (x i)∩K)).card+1 := by
    have hij : i≠j := by
      intro e
      subst j
      have h : x i∈mx i := he.symm ▸ mem_singleton_self _
      exact (mem_cutNbrs.mp (mem_inter.mp h).1).ne rfl
    have hC := hSCount i (by simp [he]) (by
      intro w hw
      exact ⟨j,hij.symm,mem_singleton.mp (he ▸ hw)⟩)
    simpa [he] using hC
  have hSoleU (i j : Fin 3) (he : mx i={x j}) (b : Bool) (hb : ¬cross i (!b)) :
      triangleCount G (x i)=2 ∧ cross i b ∧ cross j b := by
    have hC := hScPair i j he
    have hSub := hWOne i b hb
    have h1 : (cutNbrs G (x i)∩K).card≤1 :=
      (card_le_card hSub).trans_eq (card_singleton _)
    have h0 := (odd_edgePairs_card_le_choose G (cutNbrs G (x i)∩K)).trans_eq
      (Nat.choose_eq_zero_of_lt (by omega : (cutNbrs G (x i)∩K).card<2))
    have hh := hCounts _ (hxH i)
    have hMid := card_le_card (inter_subset_right :
      cutNbrs G (x j)∩(cutNbrs G (x i)∩K)⊆cutNbrs G (x i)∩K)
    have hPos : 0<(cutNbrs G (x j)∩(cutNbrs G (x i)∩K)).card := by omega
    obtain ⟨w,hw⟩ := card_pos.mp hPos
    have e := mem_singleton.mp (hSub (mem_inter.mp hw).2)
    refine ⟨by omega,?_,?_⟩
    · exact mem_cutNbrs.mp ((mem_inter.mp (mem_inter.mp (e ▸ hw)).2).1)
    · exact mem_cutNbrs.mp (mem_inter.mp (e ▸ hw)).1
  have hSoleNE (hnE : ¬G.Adj k r) (i j : Fin 3) (he : mx i={x j})
      (h3 : 3≤triangleCount G (x i)) (b : Bool) : cross i b ∧ cross j b := by
    have hC := hScPair i j he
    rw [hOddZero inter_subset_right hnE] at hC
    have hLow : 2≤(cutNbrs G (x j)∩(cutNbrs G (x i)∩K)).card := by omega
    have heq : cutNbrs G (x j)∩(cutNbrs G (x i)∩K)=K :=
      eq_of_subset_of_card_le (fun _ hw=>(mem_inter.mp (mem_inter.mp hw).2).2)
        (hKCard.symm ▸ hLow)
    have hb := heq.symm ▸ hmK b
    exact ⟨mem_cutNbrs.mp (mem_inter.mp (mem_inter.mp hb).2).1,
      mem_cutNbrs.mp (mem_inter.mp hb).1⟩
  have hAOut {w : V} (hw : w∈A) : w∉B := fun h=>Finset.disjoint_left.mp hAB hw h
  have hBOut {w : V} (hw : w∈B) : w∉A := fun h=>Finset.disjoint_left.mp hAB h hw
  have hLowNe (i : Fin 3) {w : V} (hw : w∈A) : l i≠w := fun e=>hlA i (e ▸ hw)
  have hHiX (i : Fin 3) : 2≤triangleCount G (x i) := hCounts _ (hxH i)
  have hCountDiff (i : Fin 3) : triangleCount G (x i)≠triangleCount G a :=
    fun h=>(hax i).symm (hCountInj (hxH i) haH h)
  have hXSymm (i j : Fin 3) : x j∈mx i ↔ x i∈mx j :=
    ⟨fun h=>mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_inter.mp h).1).symm,hxA i⟩,
      fun h=>mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp (mem_inter.mp h).1).symm,hxA j⟩⟩
  have hSLink (i : Fin 3) (he : x i=s) : (mx i).Nonempty :=
    ⟨a,mem_inter.mpr ⟨mem_cutNbrs.mpr (he.symm ▸ (mem_cutNbrs.mp hasN).symm),haA⟩⟩
  have hPairEntrant (i j : Fin 3) (hm : ((mx i).erase (x j)).Nonempty) :
      1<((cutNbrs G (x i)\B)\({x i,x j}:Finset V)).card := by
    obtain ⟨w,hw⟩ := hm
    obtain ⟨hnj,hwM⟩ := mem_erase.mp hw
    obtain ⟨hwN,hwA⟩ := mem_inter.mp hwM
    have hwi := (mem_cutNbrs.mp hwN).ne.symm
    have hli := hLowNe i (hxA i)
    have hlj := hLowNe i (hxA j)
    exact one_lt_card.mpr ⟨w,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hwN,hAOut hwA⟩,by simp [hwi,hnj]⟩,
      l i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hxl i),hlB i⟩,by simp [hli,hlj]⟩,
      (hLowNe i hwA).symm⟩
  have hPairMark (i j : Fin 3) (hij : i≠j) (hi : ((mx i).erase (x j)).Nonempty)
      (hj : ((mx j).erase (x i)).Nonempty) :
      ∃ b,rowThree b ∧ cross i b ∧ cross j b := by
    obtain ⟨w,hwB,hw3,hwi,hwj⟩ := odd_eligible_pair_requires_original_three G B hBO hBs hF
      (hAOut (hxA i)) (hAOut (hxA j)) (fun e=>hij (hx e))
      (by
        intro w hw
        rw [mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl
        · exact hPairEntrant i j hi
        · rw [Finset.pair_comm]
          exact hPairEntrant j i hj)
      (fun w hw he=>by have h := hFB3 w hw; omega)
    have hwK : w∈K := by
      by_contra hk
      exact hNoCommon w (mem_sdiff.mpr ⟨hwB,hk⟩) i j hij hwi hwj
    have he : w=k ∨ w=r := by simpa [K] using hwK
    rcases he with rfl|rfl
    · exact ⟨false,hw3,hwi.symm,hwj.symm⟩
    · exact ⟨true,hw3,hwi.symm,hwj.symm⟩
  have hCap (b : Bool) (hr : rowThree b) (h0 : cross 0 b) (h1 : cross 1 b)
      (h2 : cross 2 b) : False := by
    have h01 : x 0≠x 1 := fun e=>(by decide : (0:Fin 3)≠1) (hx e)
    have h02 : x 0≠x 2 := fun e=>(by decide : (0:Fin 3)≠2) (hx e)
    have h12 : x 1≠x 2 := fun e=>(by decide : (1:Fin 3)≠2) (hx e)
    have hSub : ({a,x 0,x 1,x 2}:Finset V)⊆cutNbrs G (mark b)\B := by
      intro w hw
      rw [mem_insert,mem_insert,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hmN b).symm,hAOut haA⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr h0.symm,hAOut (hxA 0)⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr h1.symm,hAOut (hxA 1)⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr h2.symm,hAOut (hxA 2)⟩
    have h := card_le_card hSub
    have h4 : ({a,x 0,x 1,x 2}:Finset V).card=4 := by simp [hax,h01,h02,h12]
    change (cutNbrs G (mark b)\B).card=3 at hr
    omega
  have haS : a≠s := (mem_cutNbrs.mp hasN).ne
  have hSMark (i j : Fin 3) (b : Bool) (hij : i≠j)
      (his : x i≠s) (hjs : x j≠s) (hsb : sCross b) (hr : rowThree b)
      (hbi : cross i b) (hbj : cross j b) : False := by
    have hij' : x i≠x j := fun e=>hij (hx e)
    have hSub : ({a,s,x i,x j}:Finset V)⊆cutNbrs G (mark b)\B := by
      intro w hw
      rw [mem_insert,mem_insert,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr (hmN b).symm,hAOut haA⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hsb.symm,hAOut hsA⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbi.symm,hAOut (hxA i)⟩
      · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hbj.symm,hAOut (hxA j)⟩
    have h := card_le_card hSub
    have h4 : ({a,s,x i,x j}:Finset V).card=4 := by simp [haS,hax,his.symm,hjs.symm,hij']
    change (cutNbrs G (mark b)\B).card=3 at hr
    omega
  have hSwap (he : G.Adj k r) (i j : Fin 3) (b : Bool) (hij : i≠j)
      (his : x i≠s) (hjs : x j≠s)
      (hi : ((mx i).erase (x j)).Nonempty ∨ cross i b)
      (hj : ((mx j).erase (x i)).Nonempty ∨ cross j b) :
      rowThree (!b) ∧ cross i (!b) ∧ cross j (!b) := by
    let P := (B\{mark b})∪({a,x i,x j}:Finset V)
    have hkP : mark b∉P := by
      have haM : mark b≠a := fun e=>hAOut haA (e ▸ hmB b)
      have hiM : mark b≠x i := fun e=>hAOut (hxA i) (e ▸ hmB b)
      have hjM : mark b≠x j := fun e=>hAOut (hxA j) (e ▸ hmB b)
      simp [P,haM,hiM,hjM]
    have hNotP {w : V} (hw : w∈A) (hwa : w≠a) (hwi : w≠x i) (hwj : w≠x j) :
        w∉P := by simp [P,hAOut hw,hwa,hwi,hwj]
    have hLP (d : Fin 3) : l d∉P := by
      have h1 := hLowNe d haA
      have h2 := hLowNe d (hxA i)
      have h3 := hLowNe d (hxA j)
      simp [P,hlB d,h1,h2,h3]
    have hGet (d e : Fin 3) (hd : d=i ∨ d=j) (heq : e=i ∨ e=j) (hne : d≠e)
        (hW : ((mx d).erase (x e)).Nonempty ∨ cross d b) :
        2≤(cutNbrs G (x d)\P).card := by
      rcases hW with ⟨w,hw⟩|hw
      · obtain ⟨hwe,hwM⟩ := mem_erase.mp hw
        obtain ⟨hwN,hwA⟩ := mem_inter.mp hwM
        have hwd := (mem_cutNbrs.mp hwN).ne.symm
        have hwa : w≠a := by
          intro h
          subst w
          have hAsite : x d∈cutNbrs G a∩A :=
            mem_inter.mpr ⟨mem_cutNbrs.mpr (mem_cutNbrs.mp hwN).symm,hxA d⟩
          have hds := mem_singleton.mp (hsEq ▸ hAsite)
          exact hd.elim (fun f=>his (f ▸ hds)) (fun f=>hjs (f ▸ hds))
        have hwi : w≠x i := by
          rcases hd with rfl|hd
          · exact hwd
          · exact heq.elim (fun e=> e ▸ hwe)
              (fun h=>(hne (hd.trans h.symm)).elim)
        have hwj : w≠x j := by
          rcases hd with hd|rfl
          · exact heq.elim (fun h=>(hne (hd.trans h.symm)).elim) (fun e=>e ▸ hwe)
          · exact hwd
        exact oneOrd_has_two G P (x d) (hLP d) (hNotP hwA hwa hwi hwj)
          (hLowNe d hwA) (hxl d) (mem_cutNbrs.mp hwN)
      · exact oneOrd_has_two G P (x d) (hLP d) hkP
          (fun e=>hlB d (e ▸ hmB b)) (hxl d) hw
    have hFresh (w : V) (hw : w∈({a,x i,x j}:Finset V)) : 2≤(cutNbrs G w\P).card := by
      rw [mem_insert,mem_insert,mem_singleton] at hw
      have hAc := oneOrd_has_two G P a (hNotP hsA haS.symm his.symm hjs.symm)
        hkP (fun e=>hAOut hsA (e ▸ hmB b)) (mem_cutNbrs.mp hasN) (hmN b)
      exact hw.elim (fun e=>e.symm ▸ hAc)
        (fun h=>h.elim (fun e=>e.symm ▸ hGet i j (Or.inl rfl) (Or.inr rfl) hij hi)
          (fun e=>e.symm ▸ hGet j i (Or.inr rfl) (Or.inl rfl) hij.symm hj))
    have hRegOld (w : V) (hw : w∈B) (hwK : w≠mark b) (hwR : w≠mark (!b)) :
        ¬G.Adj w a ∧ ¬(G.Adj w (x i) ∧ G.Adj w (x j)) := by
      have hwNot : w∉K := by rw [hmPair b]; simp [hwK,hwR]
      refine ⟨?_,fun hh=>hNoCommon w (mem_sdiff.mpr ⟨hw,hwNot⟩) i j hij hh.1 hh.2⟩
      intro had
      exact hwNot (hKa ▸ mem_sdiff.mpr ⟨mem_cutNbrs.mpr had.symm,hBOut hw⟩)
    obtain ⟨hr,hri,hrj⟩ := odd_ordinary_three_retain_mark_blocker G B hF hBs
      (hAOut haA) (hAOut (hxA i)) (hAOut (hxA j))
      (hax i) (hax j) (fun e=>hij (hx e)) (hmB b) (hmRel b he)
      hFB3 hRegOld hFresh
    exact ⟨hr,hri.symm,hrj.symm⟩
  exact odd_one_ordinary_support_profile_core x mx s (triangleCount G a)
    (fun i=>triangleCount G (x i)) cross sCross rowThree (G.Adj k r) hx hXSymm hSLink
    ⟨hCounts a haH,haChoose⟩ hHiX (fun _ _ e=>hx (hCountInj (hxH _) (hxH _) e))
    hCountDiff ha2 hscSome hScBoth hIsolated hSoleU hSoleNE hPairMark hCap hSMark hSwap

#print axioms odd_order33_t31_h29_one_ordinary_impossible

/-- If the larger side has no degree-four effective fragile, the actual
canonical candidate has exactly two ordinary effective fragiles, globally. -/
theorem odd_order33_t31_h29_ordinary_fragiles_exactly_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ a∈oddEffectiveFragile G c q,(cutNbrs G a).card≠4) :
    (oddEffectiveFragile G c q∪oddEffectiveFragile G c (!q)).card=2 := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let FA := oddEffectiveFragile G c q
  let FB := oddEffectiveFragile G c (!q)
  let F := FA∪FB
  obtain ⟨x,y,l,hl,_,hx,hy,hxA,hyB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨hPos,hPart,hO,_,_⟩ :=
    odd_order33_t31_h29_fragile_budget G hF hShape hn ht hh c hMax q hA x y l hx hy hl hxA hyB hL
  have hAs : A.card+1=((countSet G).card+1)/2 := by change A.card=15 at hA; omega
  have hD : ∀ a∈F,(cutNbrs G a).card=3 := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · have h1 := odd_fragile_degree_at_most_four G c hMax q ha
      have h2 := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp ha).1).1
      have h3 := hNoFour a ha
      omega
    · exact odd_small_fragile_degree_three G c hMax q hAs hF ha
  have hF2 : F.card≤2 := by
    have hEq : F.filter (fun v=>(cutNbrs G v).card=3)=F := filter_eq_self.mpr hD
    change (F.filter (fun v=>(cutNbrs G v).card=3)).card≤2 at hO
    rwa [hEq] at hO
  change F.card=2
  by_contra hNotTwo
  obtain ⟨a,ha⟩ := hPos
  have haF : a∈F := mem_union_left _ ha
  have hOne : F.card=1 := by
    have hp := card_pos.mpr ⟨a,haF⟩
    omega
  have hOneF : F={a} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr haF) (by rw [hOne,card_singleton])
  have hOneA : FA={a} := by
    have hSub : FA⊆F := subset_union_left
    refine Subset.antisymm (by simpa only [hOneF] using hSub) (singleton_subset_iff.mpr ha)
  have hAB := highSides_disjoint G c q
  have hDis : Disjoint FA FB := hAB.mono (filter_subset _ _) (filter_subset _ _)
  have hEmpty : FB=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := mem_union_right FA hw
    change w∈F at h
    rw [hOneF,mem_singleton] at h
    exact Finset.disjoint_left.mp hDis (h.symm ▸ ha) hw
  exact odd_order33_t31_h29_one_ordinary_impossible G hc hShape hn hh ht hF c hMax q hA
    a hOneA hEmpty (hD a haF)

#print axioms odd_order33_t31_h29_ordinary_fragiles_exactly_two
end Wowii384b.Kernel
