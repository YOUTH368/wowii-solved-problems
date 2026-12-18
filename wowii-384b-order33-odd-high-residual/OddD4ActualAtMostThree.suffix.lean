/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement of each indexed state, used for its opposite color. -/
def oddD4PathOppIdx (i : Fin 5) : Finset (Fin 4) :=
  if i=0 then {2,3} else if i=1 then {0,2,3} else if i=2 then {0,3}
  else if i=3 then {0,1,3} else {0,1}

/-- In every actual (33,31,29) canonical failure, every D4-flip component
has at most three mobile sites. The maximum-cut path obstruction is not
conditional on a pre-selected witness or on all component cuts having two ties. -/
theorem odd_t31_h29_d4_mobile_card_le_three
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G) :
    (oddD4Mobile G c).card≤3 := by
  classical
  by_contra hBad
  have hFour := odd_t31_h29_d4_mobile_card_le_four_unconditionally G hc hShape hn hh ht hF c
  have hM : (oddD4Mobile G c).card=4 := by omega
  obtain ⟨b,m,d,hDR,hME,hDS,hDT⟩ :=
    odd_t31_h29_four_mobile_five_projected_states G hc hShape hn hh ht hF c hM
  let M := oddD4Mobile G c
  let P := highSide G c.1 b\M
  let Q := highSide G c.1 (!b)\M
  have hSideP (i : Fin 5) : highSide G (d i).1 b=P∪(oddD4PathStateIdx i).map m := by
    rw [oddD4_highSide_fixed_union G c (d i) b (hDR i),hDS i]
  have hOpp (i : Fin 5) : oddD4State G c (d i) (!b)=(oddD4PathOppIdx i).map m := by
    rw [oddD4State_compl,hDS i,hME,←map_sdiff]
    congr 1
    fin_cases i <;> decide
  have hSideQ (i : Fin 5) : highSide G (d i).1 (!b)=Q∪(oddD4PathOppIdx i).map m := by
    rw [oddD4_highSide_fixed_union G c (d i) (!b) (hDR i),hOpp i]
  have hP : P.card=13 :=
    oddD4_fixed_color_card_thirteen G c (d 1) (d 2) b hF hh ht (hDR 1) (hDR 2)
      (by rw [hDS 1,card_map]; decide) (by rw [hDS 2,card_map]; decide)
  have hPQ : Disjoint P Q := (highSides_disjoint G c.1 b).mono sdiff_subset sdiff_subset
  have hPM : Disjoint P M := Finset.disjoint_left.mpr (fun _ hu hv=>(mem_sdiff.mp hu).2 hv)
  have hQM : Disjoint Q M := Finset.disjoint_left.mpr (fun _ hu hv=>(mem_sdiff.mp hu).2 hv)
  have hHi (v : V) (hv : v∈M) : (cutNbrs G v).card=4 ∧ cutNbrs G v ⊆ highVertices G := by
    obtain ⟨e,hER,he⟩ := mem_oddD4Mobile.mp hv
    obtain ⟨hd,hTe⟩ := mem_oddD4Ties.mp he
    obtain ⟨q,hLarge⟩ : ∃ q, (highSide G e.1 q).card=15 := by
      rcases odd_maxcut_15_14 G hF hh ht e.1 e.2 true with ⟨h,_⟩|⟨_,h⟩
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    exact ⟨hd,(odd_t31_h29_degree_four_tie_actual G hc hShape hn hh ht hF
      e.1 e.2 q hLarge hd hTe).2⟩
  have hHigh : highVertices G = (P∪Q)∪M := by
    ext v
    constructor
    · intro hv
      by_cases hvm : v∈M
      · exact mem_union_right _ hvm
      · have hh' : v∈highSide G c.1 b ∪ highSide G c.1 (!b) := (highSides_union G c.1 b).symm ▸ hv
        rcases mem_union.mp hh' with hBp|hBq
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hBp,hvm⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hBq,hvm⟩))
    · intro hv
      rcases mem_union.mp hv with hpq|hm
      · rcases mem_union.mp hpq with hp|hq
        · exact (highSide_mem.mp (mem_sdiff.mp hp).1).1
        · exact (highSide_mem.mp (mem_sdiff.mp hq).1).1
      · exact mem_highVertices.mpr (by rw [(hHi v hm).1]; decide)
  have hQ : Q.card=12 := by
    have hC := congrArg Finset.card hHigh
    rw [hh,card_union_of_disjoint (disjoint_union_left.mpr ⟨hPM,hQM⟩),
      card_union_of_disjoint hPQ,hP] at hC
    change 29=13+Q.card+(oddD4Mobile G c).card at hC
    omega
  have hBudget : ∀ w∈highVertices G,
      ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1 := by
    obtain ⟨q,hLarge⟩ : ∃ q, (highSide G c.1 q).card=15 := by
      rcases odd_maxcut_15_14 G hF hh ht c.1 c.2 true with ⟨h,_⟩|⟨_,h⟩
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    obtain ⟨x,y,L,hL,_,hx,hy,hXs,hYs,_,hN,_⟩ :=
      odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c.1 c.2 q hLarge
    exact (odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c.1 q
      x y L hx hy hL hXs hYs hN).2
  have hLocal (S : Finset V) (I : Finset (Fin 4)) (hS : Disjoint S M) :
      (S∪I.map m).card=S.card+I.card := by
    have hSub : I.map m ⊆ M := by
      change I.map m ⊆ oddD4Mobile G c
      rw [hME]
      exact map_subset_map.mpr (subset_univ _)
    rw [card_union_of_disjoint (hS.mono_right hSub),card_map]
  have hProj (i : Fin 5) (q : Bool) (S : Finset V)
      (hS : highSide G (d i).1 q=S) (hC : S.card=15) :
      OddP4MaxCutWitness G m S (oddD4PathTiesIdx i) := by
    refine ⟨(d i).1,q,(d i).2,hS,?_⟩
    rw [←odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF (d i).1 (d i).2 q
      (hS.symm ▸ hC),hDT i]
  have hp1 : OddP4MaxCutWitness G m (Q∪({0,2,3} : Finset (Fin 4)).map m) {0,2} :=
    hProj 1 (!b) _ (hSideQ 1) (by rw [hLocal _ _ hQM,hQ]; decide)
  have hp2 : OddP4MaxCutWitness G m (Q∪({0,1,3} : Finset (Fin 4)).map m) {1,3} :=
    hProj 3 (!b) _ (hSideQ 3) (by rw [hLocal _ _ hQM,hQ]; decide)
  have hq01 : OddP4MaxCutWitness G m (P∪({0,1} : Finset (Fin 4)).map m) {0} :=
    hProj 0 b _ (hSideP 0) (by rw [hLocal _ _ hPM,hP]; decide)
  have hq12 : OddP4MaxCutWitness G m (P∪({1,2} : Finset (Fin 4)).map m) {1,2} :=
    hProj 2 b _ (hSideP 2) (by rw [hLocal _ _ hPM,hP]; decide)
  have hq23 : OddP4MaxCutWitness G m (P∪({2,3} : Finset (Fin 4)).map m) {3} :=
    hProj 4 b _ (hSideP 4) (by rw [hLocal _ _ hPM,hP]; decide)
  have hmM (i : Fin 4) : m i∈M := by
    change m i∈oddD4Mobile G c
    rw [hME]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hHH : highVertices G=(P∪Q)∪Finset.univ.map m := hHigh.trans (congrArg _ hME)
  exact odd_p4_canonical_max_cut_projections_impossible G m P Q hShape hn ht hh
    hP hQ hPQ (hME ▸ hPM) (hME ▸ hQM)
    (fun i=>hHH ▸ (hHi _ (hmM i)).2) (fun i=>(hHi _ (hmM i)).1)
    hHH hBudget hp1 hp2 hq01 hq12 hq23 hF

#print axioms odd_t31_h29_d4_mobile_card_le_three
end Wowii384b.Kernel
