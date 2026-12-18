import OddFragileBudget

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
end Wowii384b.Kernel
