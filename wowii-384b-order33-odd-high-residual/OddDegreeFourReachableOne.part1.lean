/- SPDX-License-Identifier: MIT -/
import OddOrdinaryCaseClosed
import OddTripleCanonicalExclusion
import OddSplitForcesFragile

/- SPDX-License-Identifier: MIT -/

namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One of the two reachable max-cut frames for a mobile triangle. Only the
two mobile vertices on the large high side may have rows of size two. -/
theorem odd_mobile_fixed_side_deg
    (G : SimpleGraph V) (S T X : Finset V) (s x : V)
    (hST : Disjoint S T) (hSX : Disjoint S X)
    (hsT : s ∉ T) (hsX : s ∉ X)
    (hBase : CanOmit G (T ∪ X)) (hF : Fails G)
    (hSize : (T∪X).card+1 = ((countSet G).card+1)/2)
    (hReg : ∀ v∈T, 3≤((cutNbrs G v)\(T∪X)).card)
    (hX : ∀ m∈X, cutNbrs G m ∩ S = {x}) :
    ∀ w∈S, w≠x → (cutNbrs G w∩insert s S).card≤1 := by
  intro w hw hn
  by_contra h
  have hD : Disjoint (T ∪ X) (insert s S) := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    rcases mem_insert.mp hvB with rfl|hvS
    · exact (mem_union.mp hvA).elim hsT hsX
    · exact (mem_union.mp hvA).elim
        (fun ht => Finset.disjoint_left.mp hST hvS ht)
        (fun hx => Finset.disjoint_left.mp hSX hvS hx)
  have wA : w∉T∪X := by
    intro hA
    exact Finset.disjoint_left.mp hD hA (mem_insert_of_mem hw)
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (Nat.lt_of_not_ge h)
  obtain ⟨huN,huB⟩ := mem_inter.mp hu
  obtain ⟨hvN,hvB⟩ := mem_inter.mp hv
  have hwu := mem_cutNbrs.mp huN
  have hwv := mem_cutNbrs.mp hvN
  refine odd_regular_add_one_failure G (T∪X) hBase hF hSize wA
    (fun huA => Finset.disjoint_left.mp hD huA huB)
    (fun hvA => Finset.disjoint_left.mp hD hvA hvB)
    hwu.ne.symm hwv.ne.symm huv hwu hwv ?_
  intro m hm had
  rcases mem_union.mp hm with hmT|hmX
  · exact hReg m hmT
  · exfalso
    have hM : w∈cutNbrs G m ∩ S := mem_inter.mpr ⟨mem_cutNbrs.mpr had, hw⟩
    rw [hX m hmX,mem_singleton] at hM
    exact hn hM

theorem odd_mobile_fixed_side_edge_cap (G : SimpleGraph V) (S : Finset V)
    {s x y : V} (hS : S.card=13) (hx : x∈S) (hy : y∈S) (hxy : x≠y) (hs : s∉S)
    (hsY : cutNbrs G s ∩ S = {y})
    (hDeg : ∀ w∈S, w≠x → (cutNbrs G w∩insert s S).card≤1) :
    (oddEdgePairs G S).card≤11 := by
  classical
  have hys : G.Adj y s := by
    have h : y∈cutNbrs G s∩S := by rw [hsY]; simp
    exact (mem_cutNbrs.mp (mem_inter.mp h).1).symm
  have hN : cutNbrs G y ∩ S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvs : v≠s := fun e => hs (e ▸ (mem_inter.mp hv).2)
    have hPair : ({v,s}:Finset V) ⊆ cutNbrs G y ∩ insert s S := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_insert_of_mem (mem_inter.mp hv).2⟩,
        mem_inter.mpr ⟨mem_cutNbrs.mpr hys,mem_insert_self _ _⟩⟩
    have hC := card_le_card hPair
    rw [card_pair hvs] at hC
    exact (Nat.not_succ_le_self 1) (hC.trans (hDeg y hy hxy.symm))
  let R := S.erase y
  have hE : oddEdgePairs G S ⊆ oddEdgePairs G R := by
    intro e he
    obtain ⟨u,v,hu,hv,had,rfl⟩ := (odd_mem_edgePairs G S e).mp he
    have huY : u≠y := by
      rintro rfl
      have h : v∈cutNbrs G u∩S := mem_inter.mpr ⟨mem_cutNbrs.mpr had,hv⟩
      rw [hN] at h
      simp at h
    have hvY : v≠y := by
      rintro rfl
      have h : u∈cutNbrs G v∩S := mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hu⟩
      rw [hN] at h
      simp at h
    exact (odd_mem_edgePairs G R _).mpr ⟨u,v,mem_erase.mpr ⟨huY,hu⟩,mem_erase.mpr ⟨hvY,hv⟩,had,rfl⟩
  have hRx : ({x}:Finset V) ⊆ R := singleton_subset_iff.mpr (mem_erase.mpr ⟨hxy,hx⟩)
  have hCR : R.card=12 := by
    dsimp [R]
    rw [card_erase_of_mem hy,hS]
  have hE' := odd_edgePairs_charge_low_degree G R {x} hRx 1 (by
    intro w hw
    have hw' : w∈S := (mem_erase.mp (mem_sdiff.mp hw).1).2
    have hwx : w≠x := by simpa using (mem_sdiff.mp hw).2
    have hsub : (cutNbrs G w∩R)⊆(cutNbrs G w∩insert s S) := by
      intro z hz
      obtain ⟨hzN,hzR⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨hzN,mem_insert_of_mem (mem_erase.mp hzR).2⟩
    exact (card_le_card hsub).trans (hDeg w hw' hwx))
  apply (card_le_card hE).trans
  rw [hCR,card_singleton] at hE'
  exact hE'.trans (by decide)

theorem odd_mobile_fixed_regular_triangle_cap (G : SimpleGraph V)
    (S T M L : Finset V) (w : V) (hST : Disjoint S T) (hT : T.card=13)
    (hEdge : (oddEdgePairs G T).card≤11)
    (hCover : cutNbrs G w ⊆ ((S∪T)∪M)∪L)
    (hNoM : ∀ m∈M, ¬G.Adj w m)
    (hDeg : (cutNbrs G w∩S).card≤1)
    (hBudget : ∑ l∈L, ((cutNbrs G l).card-1)≤1) :
    triangleCount G w≤25 := by
  let N := cutNbrs G w ∩ S
  have hNT : Disjoint N T := hST.mono inter_subset_right Subset.rfl
  have hCover' : cutNbrs G w ⊆ (N∪T)∪L := by
    intro v hv
    rcases mem_union.mp (hCover hv) with hSTm|hL
    · rcases mem_union.mp hSTm with hST'|hM
      · rcases mem_union.mp hST' with hS|hT
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,hS⟩))
        · exact mem_union_left _ (mem_union_right _ hT)
      · exact (hNoM v hM (mem_cutNbrs.mp hv)).elim
    · exact mem_union_right _ hL
  have hb := odd_triangle_count_high_partition_cap G w N T L hNT hCover' hBudget
  have hn : N.card≤1 := hDeg
  have hN0 : (oddEdgePairs G N).card=0 := Nat.eq_zero_of_le_zero
    ((odd_edgePairs_card_le_choose G N).trans_eq (Nat.choose_eq_zero_of_lt (by omega)))
  have hCross : (∑ v∈N, (cutNbrs G v∩T).card)≤13 := by
    calc
      _ ≤ ∑ _v∈N, T.card := sum_le_sum (fun _ _ => card_le_card inter_subset_right)
      _ = N.card * 13 := by rw [sum_const_nat (m:=T.card) (fun _ _ => rfl)]; simp [hT]
      _ ≤ 13 := by exact (Nat.mul_le_mul_right 13 hn).trans_eq (by decide)
  omega

#print axioms odd_mobile_fixed_side_deg
#print axioms odd_mobile_fixed_side_edge_cap
#print axioms odd_mobile_fixed_regular_triangle_cap
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem odd_mobile_regular_noAdj
    (G : SimpleGraph V) (S X : Finset V) (s x y w : V)
    (hX : ∀ m∈X, cutNbrs G m∩S={x}) (hs : cutNbrs G s∩S={y})
    (hw : w∈S) (h₁ : w≠x) (h₂ : w≠y) :
    ∀ m∈insert s X, ¬ G.Adj w m := by
  intro m hm had
  have h : w∈cutNbrs G m∩S := mem_inter.mpr ⟨mem_cutNbrs.mpr had.symm,hw⟩
  rcases mem_insert.mp hm with rfl|hm
  · rw [hs,mem_singleton] at h
    exact h₂ h
  · rw [hX m hm,mem_singleton] at h
    exact h₁ h

/-- Final obstruction to a mobile triangle with the support path
p--(a,b), t--(a,d), r--(c,d). For each fixed side it suffices to use one
reachable maximal cut; the hypotheses below record their omit rows. -/
theorem odd_mobile_terminal
    (G : SimpleGraph V) (P Q : Finset V) (p t r a b c d : V)
    (hP : P.card=13) (hQ : Q.card=13) (hPQ : Disjoint P Q)
    (hpM : Disjoint ({p,t,r}:Finset V) P)
    (hqM : Disjoint ({p,t,r}:Finset V) Q)
    (hpt : p≠t) (hpr : p≠r) (htr : t≠r)
    (ha : a∈P) (hc : c∈P) (hac : a≠c)
    (hb : b∈Q) (hd : d∈Q) (hbd : b≠d)
    (hPP : cutNbrs G p ∩ P = {a}) (hTP : cutNbrs G t ∩ P = {a})
    (hRP : cutNbrs G r ∩ P = {c})
    (hPQ' : cutNbrs G p ∩ Q = {b})
    (hTQ : cutNbrs G t ∩ Q = {d}) (hRQ : cutNbrs G r ∩ Q = {d})
    (hA : CanOmit G (Q∪({p,t}:Finset V)))
    (hB : CanOmit G (P∪({t,r}:Finset V)))
    (hRegA : ∀ v∈Q, 3≤((cutNbrs G v)\(Q∪({p,t}:Finset V))).card)
    (hRegB : ∀ v∈P, 3≤((cutNbrs G v)\(P∪({t,r}:Finset V))).card)
    (hF : Fails G) (hT : (countSet G).card=31)
    (hH : highVertices G = (P∪Q)∪({p,t,r}:Finset V))
    (hHc : (highVertices G).card=29)
    (hInj : Set.InjOn (triangleCount G) (highVertices G : Set V))
    (hMin : ∀ v∈highVertices G, 2≤triangleCount G v)
    (hMobile : ∀ m∈({p,t,r}:Finset V), triangleCount G m≤4)
    (hBudget : ∀ w∈highVertices G, ∑ l∈(cutNbrs G w\highVertices G), ((cutNbrs G l).card-1)≤1) :
    False := by
  classical
  let M : Finset V := {p,t,r}
  let L (w : V) := cutNbrs G w\highVertices G
  have mA : ({p,t}:Finset V) ⊆ M := by
    intro v hv
    rcases (by simpa only [mem_insert,mem_singleton] using hv : v=p ∨ v=t) with rfl|rfl <;> simp [M]
  have mB : ({t,r}:Finset V) ⊆ M := by
    intro v hv
    rcases (by simpa only [mem_insert,mem_singleton] using hv : v=t ∨ v=r) with rfl|rfl <;> simp [M]
  have hmP : Disjoint P M := hpM.symm
  have hmQ : Disjoint Q M := hqM.symm
  have hPX := hmP.mono Subset.rfl mA
  have hQX := hmQ.mono Subset.rfl mB
  have hpP : p∉P := fun h => Finset.disjoint_left.mp hpM (by simp) h
  have hpQ : p∉Q := fun h => Finset.disjoint_left.mp hqM (by simp) h
  have hrP : r∉P := fun h => Finset.disjoint_left.mp hpM (by simp) h
  have hrQ : r∉Q := fun h => Finset.disjoint_left.mp hqM (by simp) h
  have hSetA : (Q∪({p,t}:Finset V)).card+1 = ((countSet G).card+1)/2 := by
    rw [card_union_of_disjoint (hmQ.mono Subset.rfl mA),card_pair hpt,hQ,hT]
  have hSetB : (P∪({t,r}:Finset V)).card+1 = ((countSet G).card+1)/2 := by
    rw [card_union_of_disjoint (hmP.mono Subset.rfl mB),card_pair htr,hP,hT]
  have hAP (m : V) (hm : m∈({p,t}:Finset V)) : cutNbrs G m∩P={a} := by
    rcases (by simpa only [mem_insert,mem_singleton] using hm : m=p ∨ m=t) with rfl|rfl
    · exact hPP
    · exact hTP
  have hBQ (m : V) (hm : m∈({t,r}:Finset V)) : cutNbrs G m∩Q={d} := by
    rcases (by simpa only [mem_insert,mem_singleton] using hm : m=t ∨ m=r) with rfl|rfl
    · exact hTQ
    · exact hRQ
  have hDegP := odd_mobile_fixed_side_deg G P Q {p,t} r a hPQ hPX hrQ
    (by simp [hpr.symm,htr.symm]) hA hF hSetA hRegA hAP
  have hDegQ := odd_mobile_fixed_side_deg G Q P {t,r} p d hPQ.symm hQX hpP
    (by simp [hpt,hpr]) hB hF hSetB hRegB hBQ
  have hEP := odd_mobile_fixed_side_edge_cap G P hP ha hc hac hrP hRP hDegP
  have hEQ := odd_mobile_fixed_side_edge_cap G Q hQ hd hb hbd.symm hpQ hPQ' hDegQ
  have hMP : insert r ({p,t}:Finset V) = M := by
    ext m
    simp only [M,mem_insert,mem_singleton]
    tauto
  have hMQ : insert p ({t,r}:Finset V) = M := rfl
  have hCover (w : V) : cutNbrs G w⊆((P∪Q)∪M)∪L w := by
    intro z hzN
    by_cases hz : z∈highVertices G
    · exact mem_union_left _ (hH ▸ hz)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hzN,hz⟩)
  have hDegSub (w s : V) (S : Finset V)
      (h : (cutNbrs G w∩insert s S).card≤1) : (cutNbrs G w∩S).card≤1 :=
    (card_le_card (inter_subset_inter Subset.rfl (subset_insert _ _))).trans h
  have hCapP (w : V) (hw : w∈P) (hwA : w≠a) (hwC : w≠c) : triangleCount G w≤25 := by
    have hm := odd_mobile_regular_noAdj G P {p,t} r a c w hAP hRP hw hwA hwC
    rw [hMP] at hm
    exact odd_mobile_fixed_regular_triangle_cap G P Q M (L w) w hPQ hQ hEQ
      (hCover w) hm (hDegSub w r P (hDegP w hw hwA))
      (hBudget w (hH.symm ▸ mem_union_left _ (mem_union_left _ hw)))
  have hCapQ (w : V) (hw : w∈Q) (hwB : w≠b) (hwD : w≠d) : triangleCount G w≤25 := by
    have hm := odd_mobile_regular_noAdj G Q {t,r} p d b w hBQ hPQ' hw hwD hwB
    rw [hMQ] at hm
    exact odd_mobile_fixed_regular_triangle_cap G Q P M (L w) w hPQ.symm hP hEP
      (by rw [union_comm Q P]; exact hCover w) hm (hDegSub w p Q (hDegQ w hw hwD))
      (hBudget w (hH.symm ▸ mem_union_left _ (mem_union_right _ hw)))
  let K : Finset V := {a,b,c,d}
  have hSub : (highVertices G).filter (fun v => 25<triangleCount G v) ⊆ K := by
    intro w hw
    obtain ⟨hwH,hHe⟩ := mem_filter.mp hw
    by_contra h
    have hwA : w≠a := fun e => h (by simp [K,e])
    have hwB : w≠b := fun e => h (by simp [K,e])
    have hwC : w≠c := fun e => h (by simp [K,e])
    have hwD : w≠d := fun e => h (by simp [K,e])
    rw [hH] at hwH
    rcases mem_union.mp hwH with hPQ'|hm
    · rcases mem_union.mp hPQ' with hP'|hQ'
      · exact Nat.not_lt_of_ge (hCapP w hP' hwA hwC) hHe
      · exact Nat.not_lt_of_ge (hCapQ w hQ' hwB hwD) hHe
    · exact Nat.not_lt_of_ge ((hMobile w hm).trans (by decide)) hHe
  have hcK : K.card≤4 := by
    change ({a,b,c,d}:Finset V).card ≤ 4
    calc
      _ ≤ ({b,c,d}:Finset V).card+1 := card_insert_le _ _
      _ ≤ ({c,d}:Finset V).card+2 := by have h := card_insert_le b ({c,d}:Finset V); omega
      _ ≤ ({d}:Finset V).card+3 := by have h := card_insert_le c ({d}:Finset V); omega
      _ = 4 := by simp
  have hHeavy := odd_distinct_high_heavy_card (highVertices G) (triangleCount G) 25 hInj hMin
  rw [hHc] at hHeavy
  exact (by decide : ¬ (29-(25-1) ≤ 4)) (hHeavy.trans ((card_le_card hSub).trans hcK))

#print axioms odd_mobile_terminal
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical source-shaped wrapper: two reachable maximum cuts with precisely
the displayed effective fragile rows suffice to exclude the mobile frame. -/
theorem odd_mobile_terminal_of_maximum_cuts
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (ht : (countSet G).card=31) (hh : (highVertices G).card=29)
    (hF : Fails G)
    (P Q : Finset V) (p t r a b c d : V)
    (hP : P.card=13) (hQ : Q.card=13) (hPQ : Disjoint P Q)
    (hpM : Disjoint ({p,t,r}:Finset V) P) (hqM : Disjoint ({p,t,r}:Finset V) Q)
    (hpt : p≠t) (hpr : p≠r) (htr : t≠r)
    (ha : a∈P) (hc' : c∈P) (hac : a≠c) (hb : b∈Q) (hd : d∈Q) (hbd : b≠d)
    (hPP : cutNbrs G p ∩ P = {a}) (hTP : cutNbrs G t ∩ P = {a})
    (hRP : cutNbrs G r ∩ P = {c})
    (hPQ' : cutNbrs G p ∩ Q = {b})
    (hTQ : cutNbrs G t ∩ Q = {d}) (hRQ : cutNbrs G r ∩ Q = {d})
    (fA fB : V→Bool) (qA qB : Bool)
    (hMaxA : ∀ f, cutScore G f≤cutScore G fA)
    (hMaxB : ∀ f, cutScore G f≤cutScore G fB)
    (hA : highSide G fA qA = Q∪({p,t}:Finset V))
    (hB : highSide G fB qB = P∪({t,r}:Finset V))
    (hFragA : oddEffectiveFragile G fA qA = {p,t})
    (hFragB : oddEffectiveFragile G fB qB = {t,r})
    (hH : highVertices G = (P∪Q)∪({p,t,r}:Finset V))
    (hMobile : ∀ m∈({p,t,r}:Finset V), triangleCount G m≤4) :
    False := by
  classical
  have mA : ({p,t}:Finset V) ⊆ ({p,t,r}:Finset V) := by
    intro w hw
    rcases (by simpa only [mem_insert,mem_singleton] using hw : w=p ∨ w=t) with rfl|rfl <;> simp
  have mB : ({t,r}:Finset V) ⊆ ({p,t,r}:Finset V) := by
    intro w hw
    exact mem_insert_of_mem hw
  have hSizeA : (highSide G fA qA).card=15 := by
    rw [hA,card_union_of_disjoint (hqM.symm.mono Subset.rfl mA),card_pair hpt,hQ]
  obtain ⟨x,y,l,hl,_,hx,hy,hxS,hyS,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF fA hMaxA qA hSizeA
  obtain ⟨_,hBudget⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh fA qA x y l hx hy hl hxS hyS hL
  obtain ⟨_,hMin,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hAO := highSide_omit G fA hMaxA qA
  have hBO := highSide_omit G fB hMaxB qB
  have hRows (S X : Finset V) (z : V→Bool) (q : Bool)
      (hZ : highSide G z q=S∪X) (hO : CanOmit G (highSide G z q))
      (hSX : Disjoint S X) (hF : oddEffectiveFragile G z q=X) :
      ∀ v∈S, 3≤((cutNbrs G v)\(S∪X)).card := by
    intro v hv
    have hvH : v∈highSide G z q := hZ.symm ▸ mem_union_left _ hv
    obtain ⟨a,b,ha,hb,hab,hva,hvb⟩ := hO v hvH
    have hTwo : 2 ≤ ((cutNbrs G v)\highSide G z q).card := one_lt_card.mpr
      ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hva,ha⟩,
        b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hvb,hb⟩,hab⟩
    by_contra hNot
    have hEq : ((cutNbrs G v)\highSide G z q).card=2 := by
      rw [← hZ] at hNot
      omega
    have hMem : v∈oddEffectiveFragile G z q := mem_filter.mpr ⟨hvH,hEq⟩
    rw [hF] at hMem
    exact Finset.disjoint_left.mp hSX hv hMem
  exact odd_mobile_terminal G P Q p t r a b c d hP hQ hPQ hpM hqM hpt hpr htr
    ha hc' hac hb hd hbd hPP hTP hRP hPQ' hTQ hRQ (hA ▸ hAO) (hB ▸ hBO)
    (hRows Q _ fA qA hA hAO (hqM.symm.mono Subset.rfl mA) hFragA)
    (hRows P _ fB qB hB hBO (hpM.symm.mono Subset.rfl mB) hFragB)
    hF ht hH hh hInj hMin hMobile hBudget

#print axioms odd_mobile_terminal_of_maximum_cuts
end Wowii384b.Kernel

namespace Wowii384b.Kernel

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A degree-four vertex with six incident triangles is in a five-clique.
A degree-four neighbor then also has all six possible triangles. -/
theorem degree_four_adjacent_triangle_six (G : SimpleGraph V) {v w : V}
    (hV : (cutNbrs G v).card = 4) (hW : (cutNbrs G w).card = 4)
    (hAdj : G.Adj v w) (hT : triangleCount G v = 6) :
    triangleCount G w = 6 := by
  let S := insert v (cutNbrs G v)
  have hClique : G.IsClique (S : Set V) :=
    closed_clique_of_triangle_cap G v (by rw [hT,hV]; decide)
  have hSC : S.card = 5 := by
    rw [show S = insert v (cutNbrs G v) from rfl,
      card_insert_of_notMem (fun h => G.irrefl (mem_cutNbrs.mp h)),hV]
  have hIn : w ∈ S := mem_insert_of_mem (mem_cutNbrs.mpr hAdj)
  have hLow := clique_triangle_lower G S w hIn hClique
  have hHigh := triangleCount_le_choose_cutNbrs G w
  rw [hSC,show (5-1 : ℕ).choose 2 = 6 by decide] at hLow
  rw [hW,show (4 : ℕ).choose 2 = 6 by decide] at hHigh
  omega

/-- In an injectively triangle-ranked set of degree-four vertices with
triangle counts at least two, if every vertex has a neighbor in the set,
at most four vertices are possible. In particular this applies to mobile
vertices of a pure degree-four max-cut flip component. -/
theorem degree_four_adjacent_set_card_le_four (G : SimpleGraph V) (M : Finset V)
    (hDeg : ∀ v ∈ M, (cutNbrs G v).card = 4)
    (hCount : ∀ v ∈ M, 2 ≤ triangleCount G v)
    (hInj : Set.InjOn (triangleCount G) (M : Set V))
    (hNeighbor : ∀ v ∈ M, ∃ w ∈ M, G.Adj v w) : M.card ≤ 4 := by
  classical
  have hUpper (v : V) (hv : v ∈ M) : triangleCount G v ≤ 5 := by
    have hCap := triangleCount_le_choose_cutNbrs G v
    rw [hDeg v hv,show (4 : ℕ).choose 2 = 6 by decide] at hCap
    by_contra! hBad
    have hSix : triangleCount G v = 6 := by omega
    obtain ⟨w,hw,ha⟩ := hNeighbor v hv
    exact (fun h : v = w => G.irrefl (h ▸ ha))
      (hInj hv hw (hSix.trans (degree_four_adjacent_triangle_six G (hDeg v hv)
        (hDeg w hw) ha hSix).symm))
  have hSub : M.image (triangleCount G) ⊆ Icc (2 : ℕ) 5 := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨hCount v hv,hUpper v hv⟩
  have h := card_le_card hSub
  rw [card_image_of_injOn hInj,show (Icc (2 : ℕ) 5).card = 4 by decide] at h
  exact h

#print axioms degree_four_adjacent_triangle_six
#print axioms degree_four_adjacent_set_card_le_four

omit [Fintype V] in
/-- A two-neighbor symmetric row system on at most four vertices whose
neighbors are joined in the ambient graph forces an ambient clique.
The row system is the singleton-pair projection of the flip component. -/
theorem four_site_two_neighbor_clique (G : SimpleGraph V) (M : Finset V)
    (R : V → Finset V) (hM : M.card ≤ 4)
    (hSize : ∀ v ∈ M, (R v).card = 2)
    (hSub : ∀ v ∈ M, R v ⊆ M)
    (hSym : ∀ u ∈ M, ∀ v ∈ M, u ∈ R v → v ∈ R u)
    (hEdge : ∀ u ∈ M, ∀ v ∈ R u, G.Adj u v)
    (hAngle : ∀ v ∈ M, ∀ u ∈ R v, ∀ w ∈ R v, u ≠ w → G.Adj u w) :
    G.IsClique (M : Set V) := by
  classical
  intro u hu v hv huv
  by_contra hNo
  let Y := M \ ({u,v} : Finset V)
  have hy : Y.card ≤ 2 := by
    have hsub : ({u,v} : Finset V) ⊆ M :=
      insert_subset hu (singleton_subset_iff.mpr hv)
    rw [show Y = M \ ({u,v} : Finset V) from rfl,card_sdiff_of_subset hsub,card_pair huv]
    omega
  have huY : R u ⊆ Y := by
    intro x hx
    refine mem_sdiff.mpr ⟨hSub u hu hx,?_⟩
    simp only [mem_insert,mem_singleton]
    have had := hEdge u hu x hx
    rintro (rfl | rfl)
    · exact G.irrefl had
    · exact hNo had
  have hvY : R v ⊆ Y := by
    intro x hx
    refine mem_sdiff.mpr ⟨hSub v hv hx,?_⟩
    simp only [mem_insert,mem_singleton]
    have had := hEdge v hv x hx
    rintro (rfl | rfl)
    · exact hNo had.symm
    · exact G.irrefl had
  have hRE : R v = Y :=
    eq_of_subset_of_card_le hvY (by rw [hSize v hv]; exact hy)
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hSize u hu]; decide : 0 < (R u).card)
  have hxM := hSub u hu hx
  exact hNo (hAngle x hxM u (hSym x hxM u hu hx) v
    (hSym x hxM v hv (hRE.symm ▸ huY hx)) huv)

#print axioms four_site_two_neighbor_clique

/-- In the odd high-vertex case, all maximum cuts have high sides
14 and 15; this does not specify which color is larger. -/
theorem odd_maxcut_15_14 (G : SimpleGraph V) (hF : Fails G)
    (hh : (highVertices G).card = 29) (ht : (countSet G).card = 31)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c) (q : Bool) :
    ((highSide G c q).card = 15 ∧ (highSide G c (!q)).card = 14) ∨
    ((highSide G c q).card = 14 ∧ (highSide G c (!q)).card = 15) := by
  have hB (d : Bool) : (highSide G c d).card ≤ 15 := by
    by_contra! hn
    exact hF ⟨_,highSide_omit G c hMax d,by rw [ht]; omega⟩
  have hSum := highSide_card_add G c q
  have hQ := hB q
  have hNotQ := hB (!q)
  omega

private theorem odd_tie_profile_flip_max (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f ≤ cutScore G c) (v : V)
    (heq : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    ∀ f, cutScore G f ≤ cutScore G (Function.update c v (!c v)) := by
  let d := Function.update c v (!c v)
  have hsum := flip_row_sum G c v
  have hr : rowCost G c v = rowCost G d v := by
    rw [←rowCost_eq_card] at heq
    change rowCost G c v + rowCost G d v = _ at hsum
    omega
  have hs : cutScore G c = cutScore G d := by
    rw [cutScore_split G c v, cutScore_split G d v, maxCut_flip_sub G c v, hr]
  intro f
  exact (hMax f).trans_eq hs

theorem odd_t31_h29_all_low_two_supports_cross
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    {l a b : V} (hl : l ∈ lowTwo G) (hN : cutNbrs G l = {a,b}) :
    c a ≠ c b := by
  let q : Bool := if (highSide G c true).card = 15 then true else false
  have hQ : (highSide G c q).card = 15 := by
    rcases odd_maxcut_15_14 G hF hh ht c hMax true with ⟨ht',_⟩ | ⟨ht',hf'⟩
    · simp [q, ht']
    · simpa [q,ht'] using hf'
  obtain ⟨x,y,L,_,hIm,_,_,hx,hy,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hQ
  rw [←hIm] at hl
  obtain ⟨i,_,hI⟩ := mem_image.mp hl
  have he : ({x i,y i} : Finset V) = {a,b} := (hL i).symm.trans (hI ▸ hN)
  have hxC := (highSide_mem.mp (hx i)).2
  have hyC := (highSide_mem.mp (hy i)).2
  have hd : c (x i) ≠ c (y i) := by rw [hxC,hyC]; cases q <;> decide
  have ha : a = x i ∨ a = y i := by
    simpa only [mem_insert,mem_singleton] using
      (show a ∈ ({x i,y i} : Finset V) from he.symm ▸ mem_insert_self _ _)
  have hb : b = x i ∨ b = y i := by
    simpa only [mem_insert,mem_singleton] using
      (show b ∈ ({x i,y i} : Finset V) from he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have hab : a ≠ b := by
    intro e
    have hxy : x i ≠ y i := fun h => hd (congrArg c h)
    have hCard := congrArg Finset.card he
    rw [e,card_pair hxy] at hCard
    simp at hCard
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hab rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hab rfl).elim

/-- On the actual residual branch a tied site cannot be adjacent to a
degree-two low, because its tie flip would undo the split support. -/
theorem odd_t31_h29_maxcut_tie_avoids_low_two
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    {v l b : V} (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card)
    (hl : l ∈ lowTwo G) (hN : cutNbrs G l = {v,b}) : False := by
  let d := Function.update c v (!c v)
  have h1 := odd_t31_h29_all_low_two_supports_cross G hc hShape hn hh ht hF c hMax hl hN
  have h2 := odd_t31_h29_all_low_two_supports_cross G hc hShape hn hh ht hF d
    (odd_tie_profile_flip_max G c hMax v hTie) hl hN
  have hne : b ≠ v := fun he => h1 (congrArg c he.symm)
  apply h2
  change Function.update c v (!c v) v = Function.update c v (!c v) b
  rw [Function.update_self,Function.update_of_ne hne]
  cases hcV : c v <;> cases hcB : c b <;> simp_all

#print axioms odd_maxcut_15_14
#print axioms odd_t31_h29_all_low_two_supports_cross
#print axioms odd_t31_h29_maxcut_tie_avoids_low_two

/-- Every degree-four max-cut tie lies on the larger side and is
effectively fragile there. Its full neighborhood consists of highs. -/
theorem odd_t31_h29_degree_four_tie_actual
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V = 33) (hh : (highVertices G).card = 29)
    (ht : (countSet G).card = 31) (hF : Fails G)
    (c : V → Bool) (hMax : ∀ f, cutScore G f ≤ cutScore G c)
    (q : Bool) (hA : (highSide G c q).card = 15)
    {v : V} (hD : (cutNbrs G v).card = 4)
    (hTie : (cutNbrs G v).card = 2*(crossNbrs G c v).card) :
    v ∈ oddEffectiveFragile G c q ∧ cutNbrs G v ⊆ highVertices G := by
  have hvH : v ∈ highVertices G := mem_highVertices.mpr (by omega)
  have hAs : (highSide G c q).card+1 = ((countSet G).card+1)/2 := by omega
