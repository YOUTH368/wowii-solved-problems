import OddTwoOrdinaryOverlapExclusion

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Retain a split support, and add its low plus a marked high of the other
side. The named exceptional old high keeps the released support. All other
old rows touched by the marked high are at least three. -/
theorem odd_split_support_retain_with_exceptional_gain
    (G : SimpleGraph V) (A : Finset V) (hBase : CanOmit G A) (hF : Fails G)
    (hAs : A.card+1=((countSet G).card+1)/2)
    {x y l k r b : V} (hx : x∈A) (hy : y∉A) (hl : l∉A) (hk : k∉A)
    (hr : r∉A) (hik : k≠y) (hkl : k≠l) (hyL : y≠l) (hrk : r≠k) (hrl : r≠l)
    (hL : cutNbrs G l={x,y})
    (hkx : G.Adj k x) (hkr : G.Adj k r) (hbx : G.Adj b x) (hbr : G.Adj b r)
    (hOld : ∀ w∈A,w≠b → G.Adj w k → 3≤(cutNbrs G w\A).card) : False := by
  classical
  let P := (A\{x})∪({l,k}:Finset V)
  have hxL : x≠l := fun e=>hl (e ▸ hx)
  have hxK : x≠k := fun e=>hk (e ▸ hx)
  have hxP : x∉P := by simp [P,hxL,hxK]
  have hyP : y∉P := by simp [P,hy,hyL,hik.symm]
  have hrP : r∉P := by simp [P,hr,hrl,hrk]
  have hDis : Disjoint (A\{x}) ({l,k}:Finset V) := Finset.disjoint_left.mpr (by
    intro w hw hwP
    rw [mem_insert,mem_singleton] at hwP
    exact hwP.elim (fun e=>hl (e ▸ (mem_sdiff.mp hw).1)) (fun e=>hk (e ▸ (mem_sdiff.mp hw).1)))
  have hCard : P.card=A.card+1 := by
    change ((A\{x})∪({l,k}:Finset V)).card=_
    rw [card_union_of_disjoint hDis,card_sdiff_of_subset (singleton_subset_iff.mpr hx),
      card_singleton,card_pair hkl.symm]
    have hp := card_pos.mpr ⟨x,hx⟩
    omega
  apply hF
  refine ⟨P,?_,(hCard.trans hAs).ge⟩
  intro w hwP
  rcases mem_union.mp hwP with hwA|hwlk
  · by_cases hEq : w=b
    · subst w
      exact ⟨x,r,hxP,hrP,fun e=>hr (e ▸ hx),hbx,hbr⟩
    · have hwAL : ¬G.Adj w l := by
        intro had
        have he := mem_cutNbrs.mpr had.symm
        rw [hL,mem_insert,mem_singleton] at he
        exact he.elim (fun e=>(mem_sdiff.mp hwA).2 (mem_singleton.mpr e))
          (fun e=>hy (e ▸ (mem_sdiff.mp hwA).1))
      by_cases hwK : G.Adj w k
      · let N := (cutNbrs G w\A).erase k
        have hN : 1<N.card := by
          have h := pred_card_le_card_erase (s:=cutNbrs G w\A) (a:=k)
          have hh := hOld w (mem_sdiff.mp hwA).1 hEq hwK
          change (cutNbrs G w\A).card-1≤N.card at h
          omega
        obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hN
        have hRetain (t : V) (ht : t∈N) : t∉P ∧ G.Adj w t := by
          obtain ⟨htK,htN⟩ := mem_erase.mp ht
          obtain ⟨hN,hA⟩ := mem_sdiff.mp htN
          have had := mem_cutNbrs.mp hN
          exact ⟨fun h=> (mem_union.mp h).elim (fun h=>hA (mem_sdiff.mp h).1)
            (fun h=>(mem_insert.mp h).elim (fun e=>hwAL (e ▸ had))
              (fun e=>htK (mem_singleton.mp e))),had⟩
        exact ⟨u,v,(hRetain u hu).1,(hRetain v hv).1,hne,(hRetain u hu).2,(hRetain v hv).2⟩
      · obtain ⟨u,v,hu,hv,hne,hwu,hwv⟩ := hBase w (mem_sdiff.mp hwA).1
        have hO (t : V) (ht : t∉A) (had : G.Adj w t) : t∉P :=
          fun h=>(mem_union.mp h).elim (fun e=>ht (mem_sdiff.mp e).1) (fun e=>
            (mem_insert.mp e).elim (fun e=>hwAL (e ▸ had)) (fun e=>hwK (mem_singleton.mp e ▸ had)))
        exact ⟨u,v,hO u hu hwu,hO v hv hwv,hne,hwu,hwv⟩
  · rw [mem_insert,mem_singleton] at hwlk
    rcases hwlk with rfl|rfl
    · exact ⟨x,y,hxP,hyP,fun e=>hy (e ▸ hx),
        mem_cutNbrs.mp (by simp [hL]),mem_cutNbrs.mp (by simp [hL])⟩
    · exact ⟨x,r,hxP,hrP,fun e=>hr (e ▸ hx),hkx,hkr⟩

#print axioms odd_split_support_retain_with_exceptional_gain
end Wowii384b.Kernel
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem ordClose_count_two_witnesses (G : SimpleGraph V) (P : Finset V)
    (w : V) {u v : V} (hu : u∉P) (hv : v∉P) (hne : u≠v)
    (hwu : G.Adj w u) (hwv : G.Adj w v) : 2≤(cutNbrs G w\P).card :=
  one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
    v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hv⟩,hne⟩

private theorem ordClose_loss_three (G : SimpleGraph V) (B : Finset V) (w a x z : V) :
    ((cutNbrs G w\B)∩({a,x,z}:Finset V)).card≤3 := by
  apply (card_le_card inter_subset_right).trans
  exact (card_insert_le _ _).trans (by
    have h := card_insert_le x ({z}:Finset V)
    rw [card_singleton] at h
    omega)

private theorem ordClose_loss_le_two (G : SimpleGraph V) (B : Finset V) (w a x z : V)
    (hne : ¬G.Adj w a ∨ ¬G.Adj w x ∨ ¬G.Adj w z) :
    ((cutNbrs G w\B)∩({a,x,z}:Finset V)).card≤2 := by
  have hPair (r s : V) : ({r,s}:Finset V).card≤2 := by
    have h := card_insert_le r ({s}:Finset V)
    rwa [card_singleton] at h
  have hM {t : V} (ht : t∈(cutNbrs G w\B)∩({a,x,z}:Finset V)) :=
    mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp ht).1).1
  rcases hne with h|h|h
  · apply (card_le_card (show (cutNbrs G w\B)∩({a,x,z}:Finset V)⊆{x,z} from ?_)).trans (hPair x z)
    intro t ht
    rw [mem_insert,mem_singleton]
    have he : t=a ∨ t=x ∨ t=z := by simpa using (mem_inter.mp ht).2
    exact he.resolve_left (fun e=>h (e ▸ hM ht))
  · apply (card_le_card (show (cutNbrs G w\B)∩({a,x,z}:Finset V)⊆{a,z} from ?_)).trans (hPair a z)
    intro t ht
    rw [mem_insert,mem_singleton]
    have he : t=a ∨ t=x ∨ t=z := by simpa using (mem_inter.mp ht).2
    exact he.imp_right (fun hh=>hh.resolve_left (fun e=>h (e ▸ hM ht)))
  · apply (card_le_card (show (cutNbrs G w\B)∩({a,x,z}:Finset V)⊆{a,x} from ?_)).trans (hPair a x)
    intro t ht
    rw [mem_insert,mem_singleton]
    have he : t=a ∨ t=x ∨ t=z := by simpa using (mem_inter.mp ht).2
    exact he.imp_right (fun hh=>hh.resolve_right (fun e=>h (e ▸ hM ht)))

private theorem ordClose_loss_regular (G : SimpleGraph V) (B : Finset V) (w a x z : V)
    (ha : ¬G.Adj w a) (hPair : ¬(G.Adj w x∧G.Adj w z)) :
    ((cutNbrs G w\B)∩({a,x,z}:Finset V)).card≤1 := by
  have hM {t : V} (ht : t∈(cutNbrs G w\B)∩({a,x,z}:Finset V)) :=
    mem_cutNbrs.mp (mem_sdiff.mp (mem_inter.mp ht).1).1
  rcases not_and_or.mp hPair with hn|hn
  · apply (card_le_card (show (cutNbrs G w\B)∩({a,x,z}:Finset V)⊆{z} from ?_)).trans_eq
      (card_singleton _)
    intro t ht
    have he : t=a ∨ t=x ∨ t=z := by simpa using (mem_inter.mp ht).2
    exact mem_singleton.mpr ((he.resolve_left (fun e=>ha (e ▸ hM ht))).resolve_left
      (fun e=>hn (e ▸ hM ht)))
  · apply (card_le_card (show (cutNbrs G w\B)∩({a,x,z}:Finset V)⊆{x} from ?_)).trans_eq
      (card_singleton _)
    intro t ht
    have he : t=a ∨ t=x ∨ t=z := by simpa using (mem_inter.mp ht).2
    exact mem_singleton.mpr ((he.resolve_left (fun e=>ha (e ▸ hM ht))).resolve_right
      (fun e=>hn (e ▸ hM ht)))

private theorem ordClose_four_outside (G : SimpleGraph V) (B : Finset V) (w a b x z : V)
    (hab : a≠b) (hax : a≠x) (haz : a≠z) (hbx : b≠x) (hbz : b≠z) (hxz : x≠z)
    (ha : a∉B) (hb : b∉B) (hx : x∉B) (hz : z∉B)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwx : G.Adj w x) (hwz : G.Adj w z) :
    4≤(cutNbrs G w\B).card := by
  have hSub : ({a,b,x,z}:Finset V)⊆cutNbrs G w\B := by
    intro t ht
    rw [mem_insert,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwx,hx⟩
    · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwz,hz⟩
  have hcard : ({a,b,x,z}:Finset V).card=4 := by simp [hab,hax,haz,hbx,hbz,hxz]
  exact (le_of_eq hcard.symm).trans (card_le_card hSub)

end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The disjoint-mark configuration for the two ordinary fragiles is
impossible on a designated maximum cut of the actual 33/31/29 candidate. -/
theorem odd_order33_t31_h29_ordinary_disjoint_marks_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ f∈oddEffectiveFragile G c q,(cutNbrs G f).card≠4)
    {a b p r u v : V} (ha : a∈oddEffectiveFragile G c q) (hb : b∈oddEffectiveFragile G c q)
    (hab : a≠b) (hma : triangleCount G a=2) (hmb : triangleCount G b=3)
    (hpr : p≠r) (huv : u≠v) (hMarkDis : Disjoint ({p,r}:Finset V) {u,v})
    (hKA : cutNbrs G a∩highSide G c (!q)={p,r})
    (hKB : cutNbrs G b∩highSide G c (!q)={u,v}) : False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let T : Finset V := {u,v}
  let U : Finset V := {p,r}
  let K : Finset V := U∪T
  have hAB := highSides_disjoint G c q
  have hABH : A∪B=highVertices G := highSides_union G c q
  have hAC : A.card=15 := hA
  have hBC : B.card=14 := by
    have h := highSide_card_add G c q
    change A.card+B.card=_ at h
    omega
  have hAs : A.card+1=((countSet G).card+1)/2 := by omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hAO := highSide_omit G c hMax q
  have hBO := highSide_omit G c hMax (!q)
  have hAOut {w : V} (hw : w∈A) : w∉B := fun h=>Finset.disjoint_left.mp hAB hw h
  have hBOut {w : V} (hw : w∈B) : w∉A := fun h=>Finset.disjoint_left.mp hAB h hw
  obtain ⟨hF2,hFBE,hIndependent⟩ := odd_order33_t31_h29_ordinary_fragiles_two_large_no_small
    G hc hShape hn hh ht hF c hMax q hA hNoFour
  have hNotAB := hIndependent a ha b hb
  have hFA : oddEffectiveFragile G c q={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [hF2,card_pair hab]
  have hOld2 (P : Finset V) (hP : CanOmit G P) (w : V) (hw : w∈P) :
      2≤(cutNbrs G w\P).card := by
    obtain ⟨x,y,hx,hy,hne,hwa,hwb⟩ := hP w hw
    exact ordClose_count_two_witnesses G P w hx hy hne hwa hwb
  have hB3 (w : V) (hw : w∈B) : 3≤(cutNbrs G w\B).card := by
    have h2 := hOld2 B hBO w hw
    by_contra h
    have hF' : w∈oddEffectiveFragile G c (!q) := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\B).card=2
      omega⟩
    simp [hFBE] at hF'
  have hA3 (w : V) (hw : w∈A) (ha' : w≠a) (hb' : w≠b) :
      3≤(cutNbrs G w\A).card := by
    have h2 := hOld2 A hAO w hw
    by_contra h
    have hF' : w∈oddEffectiveFragile G c q := mem_filter.mpr ⟨hw,by
      change (cutNbrs G w\A).card=2
      omega⟩
    have hp : w∈({a,b}:Finset V) := hFA ▸ hF'
    simp [ha',hb'] at hp
  obtain ⟨haA,haRow⟩ := mem_filter.mp ha
  obtain ⟨hbA,hbRow⟩ := mem_filter.mp hb
  change a∈A at haA
  change b∈A at hbA
  change (cutNbrs G a\A).card=2 at haRow
  change (cutNbrs G b\A).card=2 at hbRow
  have haH := (highSide_mem.mp haA).1
  have hbH := (highSide_mem.mp hbA).1
  obtain ⟨_,hCounts,hInj⟩ := canonical_high_two_below_count G hShape (by omega) (by omega)
  have hD (w : V) (hw : w∈oddEffectiveFragile G c q) : (cutNbrs G w).card=3 := by
    have hlo := mem_highVertices.mp (highSide_mem.mp (mem_filter.mp hw).1).1
    have hhi := odd_fragile_degree_at_most_four G c hMax q hw
    have hne := hNoFour w hw
    omega
  change cutNbrs G a∩B=U at hKA
  change cutNbrs G b∩B=T at hKB
  have hUS : U⊆B := fun _ hz=>(mem_inter.mp (hKA.symm ▸ hz)).2
  have hTS : T⊆B := fun _ hz=>(mem_inter.mp (hKB.symm ▸ hz)).2
  have hKS : K⊆B := union_subset hUS hTS
  have hUC : U.card=2 := by simp [U,hpr]
  have hTC : T.card=2 := by simp [T,huv]
  have hKC : K.card=4 := by rw [show K=U∪T from rfl,card_union_of_disjoint hMarkDis,hUC,hTC]
  have hUmem : u∈T := by simp [T]
  have hVmem : v∈T := by simp [T]
  have hUB := hTS hUmem
  have hVB := hTS hVmem
  have hOutB : cutNbrs G b\A=T := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hN,hB'⟩ := mem_inter.mp (hKB.symm ▸ hz)
      exact mem_sdiff.mpr ⟨hN,hBOut hB'⟩
    · rw [hTC,hbRow]
  have hbIn : (cutNbrs G b∩A).card=1 := by
    have h := card_sdiff_add_card_inter (cutNbrs G b) A
    have hd := hD b hb
    omega
  obtain ⟨sb,hsb⟩ := card_eq_one.mp hbIn
  have hsbN : sb∈cutNbrs G b∩A := hsb.symm ▸ mem_singleton_self _
  have hsbA := (mem_inter.mp hsbN).2
  have hbSb := mem_cutNbrs.mp (mem_inter.mp hsbN).1
  have hSbT : T⊆cutNbrs G sb := by
    have hS : Disjoint ({sb}:Finset V) T := by
      apply Finset.disjoint_left.mpr
      intro z hz hzT
      exact hAOut (mem_singleton.mp hz ▸ hsbA) (hTS hzT)
    have hN : cutNbrs G b=({sb}:Finset V)∪T := by rw [←hsb,←hOutB,union_comm,sdiff_union_inter]
    have h1 : (oddEdgePairs G ({sb}:Finset V)).card=0 :=
      Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
    have hForm : 3=(if G.Adj u v then 1 else 0)+(cutNbrs G sb∩T).card := by
      rw [←hmb,odd_triangleCount_eq_edgePairs,hN,odd_edgePairs_card_union G _ _ hS,h1,
        zero_add,sum_singleton,odd_two_vertex_edgePairs_card G huv]
    have H := (card_le_card (inter_subset_right : cutNbrs G sb∩T⊆T)).trans_eq hTC
    have h2 : (cutNbrs G sb∩T).card=2 := by split at hForm <;> omega
    have hEq := eq_of_subset_of_card_le (inter_subset_right : cutNbrs G sb∩T⊆T)
      (by rw [h2,hTC])
    exact fun z hz=>(mem_inter.mp (hEq.symm ▸ hz)).1
  have hUV : G.Adj u v := by
    have hS : Disjoint ({sb}:Finset V) T := by
      apply Finset.disjoint_left.mpr
      intro z hz hzT
      exact hAOut (mem_singleton.mp hz ▸ hsbA) (hTS hzT)
    have hN : cutNbrs G b=({sb}:Finset V)∪T := by rw [←hsb,←hOutB,union_comm,sdiff_union_inter]
    have h1 : (oddEdgePairs G ({sb}:Finset V)).card=0 :=
      Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
    by_contra h
    have hForm := hmb
    rw [odd_triangleCount_eq_edgePairs,hN,odd_edgePairs_card_union G _ _ hS,h1,
      zero_add,sum_singleton,odd_two_vertex_edgePairs_card G huv,if_neg h,zero_add] at hForm
    have h2 := (card_le_card (inter_subset_right : cutNbrs G sb∩T⊆T)).trans_eq hTC
    omega
  let mark := fun ε : Bool=>if ε then v else u
  have hmT (ε : Bool) : mark ε∈T := by cases ε <;> simp [mark,T]
  have hmB' (ε : Bool) : mark ε∈B := hTS (hmT ε)
  have hmF (ε : Bool) : G.Adj b (mark ε) := mem_cutNbrs.mp (mem_sdiff.mp (hOutB.symm ▸ hmT ε)).1
  have hmSb (ε : Bool) : G.Adj sb (mark ε) := mem_cutNbrs.mp (hSbT (hmT ε))
  have hmAdj (ε : Bool) : G.Adj (mark ε) (mark (!ε)) := by
    cases ε
    · exact hUV
    · exact hUV.symm
  have hmNe (ε : Bool) : mark ε≠mark (!ε) := (hmAdj ε).ne
  have hmNoA (ε : Bool) : ¬G.Adj a (mark ε) := by
    intro he
    have h : mark ε∈U := hKA ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he,hmB' ε⟩
    exact Finset.disjoint_left.mp hMarkDis h (hmT ε)
  obtain ⟨x,y,l,hl,him,hx,hy,hxA,hyB,_,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  obtain ⟨_,hBudget⟩ :=
    odd_order33_t31_h29_split_neighborhood_cover G hShape hn ht hh c q x y l hx hy hl hxA hyB hL
  have hxH (i : Fin 3) := (highSide_mem.mp (hxA i)).1
  have hl2 (i : Fin 3) : l i∈lowTwo G := him ▸ mem_image_of_mem l (mem_univ i)
  have hxl (i : Fin 3) : G.Adj (x i) (l i) := (mem_cutNbrs.mp (by simp [hL i])).symm
  have hlA (i : Fin 3) : l i∉A := by
    intro h
    have h2 := mem_lowTwo.mp (hl2 i)
    have h3 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hlB (i : Fin 3) : l i∉B := by
    intro h
    have h2 := mem_lowTwo.mp (hl2 i)
    have h3 := mem_highVertices.mp (highSide_mem.mp h).1
    omega
  have hxR (i : Fin 3) : x i∉oddEffectiveFragile G c q := by
    intro h
    have hcNe : c (x i)≠c (y i) := by
      rw [(highSide_mem.mp (hxA i)).2,(highSide_mem.mp (hyB i)).2]
      cases q <;> decide
    have hp := lowTwo_support_effective_outside_at_least_three G c hMax (hl2 i) (hxH i)
      (hL i) hcNe (hxl i).symm
    rw [(highSide_mem.mp (hxA i)).2] at hp
    have h2 := (mem_filter.mp h).2
    change (cutNbrs G (x i)\A).card=2 at h2
    change 3≤(cutNbrs G (x i)\A).card at hp
    omega
  have hxa (i : Fin 3) : x i≠a := fun e=>hxR i (e ▸ ha)
  have hxb (i : Fin 3) : x i≠b := fun e=>hxR i (e ▸ hb)
  have hHighFour (i : Fin 3) : 4≤triangleCount G (x i) := by
    have hlo := hCounts _ (hxH i)
    have ha' : triangleCount G (x i)≠2 := fun h=>hxa i (hInj (hxH i) haH (h.trans hma.symm))
    have hb' : triangleCount G (x i)≠3 := fun h=>hxb i (hInj (hxH i) hbH (h.trans hmb.symm))
    omega
  have hNoSb (i : Fin 3) : x i≠sb := by
    intro hi
    obtain ⟨ε,hKY⟩ : ∃ ε,mark ε≠y i := by
      by_cases he : u=y i
      · exact ⟨true,fun e=>huv (he.trans e.symm)⟩
      · exact ⟨false,he⟩
    exact odd_split_support_retain_with_exceptional_gain G A hAO hF hAs
      (hxA i) (hBOut (hyB i)) (hlA i) (hBOut (hmB' ε)) (hBOut (hmB' (!ε)))
      hKY (fun e=>hlB i (e ▸ hmB' ε)) (fun e=>hlB i (e ▸ hyB i))
      (hmNe ε).symm (fun e=>hlB i (e ▸ hmB' (!ε))) (hL i)
      (hi.symm ▸ (hmSb ε).symm) (hmAdj ε) (hi.symm ▸ hbSb) (hmF (!ε))
      (fun z hz hzb had=>hA3 z hz (fun e=>hmNoA ε (e ▸ had)) hzb)
  have hBno (i : Fin 3) : ¬G.Adj b (x i) := by
    intro he
    exact hNoSb i (mem_singleton.mp (hsb ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he,hxA i⟩))
  have hRegNo (w : V) (hw : w∈B\K) : ¬G.Adj w a ∧ ¬G.Adj w b := by
    obtain ⟨hwB,hwK⟩ := mem_sdiff.mp hw
    exact ⟨fun h=>hwK (mem_union_left _ (hKA ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwB⟩)),
      fun h=>hwK (mem_union_right _ (hKB ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwB⟩))⟩
  have hReg (w : V) (hw : w∈B\K) (z : V) (hz : z∈A) (had : G.Adj z w) :
      3≤(cutNbrs G z\A).card := by
    obtain ⟨hna,hnb⟩ := hRegNo w hw
    exact hA3 z hz (fun e=>hna (e ▸ had.symm)) (fun e=>hnb (e ▸ had.symm))
  obtain ⟨hRegIso,hNoCommon⟩ := odd_split_supports_regular_small_restrictions
    G A B K hAB hAO hF hAs x y l hx hy hl hxA hyB hlA hlB hL hReg
  let M := fun i : Fin 3=>cutNbrs G (x i)∩A
  let W := fun i : Fin 3=>cutNbrs G (x i)∩K
  let E := fun i j : Fin 3=>((M i).erase (x j)).Nonempty
  let Av := fun i j ε=>(E i j ∨ G.Adj (x i) (mark ε))∧(E j i ∨ G.Adj (x j) (mark ε))
  let Row := fun z : V=>cutNbrs G z\B
  have hSparse (i : Fin 3) (hi : (M i).card≤1)
      (hj : ∀ z∈M i, ∃ j : Fin 3,j≠i ∧ z=x j) :
      triangleCount G (x i)≤(oddEdgePairs G (W i)).card+
        (∑ z∈M i,(cutNbrs G z∩W i).card)+1 := by
    let L := cutNbrs G (x i)\highVertices G
    apply odd_support_sparse_triangle_cap G A B K L (x i) hAB
    · intro w hw
      by_cases hh : w∈highVertices G
      · exact mem_union_left _ (hABH.symm ▸ hh)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hh⟩)
    · exact hBudget _ (hxH i)
    · exact hi
    · intro w hw had z hz
      exact hRegIso i w z hw hz had.symm
    · intro w hw had z hz
      obtain ⟨j,hji,rfl⟩ := hj z hz
      exact fun hh=>hNoCommon w hw i j hji.symm had.symm hh.symm
  have hIsoCap (i : Fin 3) (hi : M i=∅) :
      triangleCount G (x i)≤(oddEdgePairs G (W i)).card+1 := by
    have h := hSparse i (by simp [hi]) (by simp [hi])
    simpa only [hi,sum_empty,add_zero] using h
  have hSole (i j : Fin 3) (hLink : (M i).Nonempty) (he : ¬E i j) :
      M i={x j} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_singleton.mpr (by by_contra hh; exact he ⟨z,mem_erase.mpr ⟨hh,hz⟩⟩)
    · simpa only [card_singleton] using Nat.succ_le_of_lt (card_pos.mpr hLink)
  have hSoleCap (i j : Fin 3) (hij : i≠j) (hi : M i={x j}) :
      triangleCount G (x i)≤(oddEdgePairs G (W i)).card+(cutNbrs G (x j)∩W i).card+1 := by
    have h := hSparse i (by simp [hi]) (by
      intro z hz
      exact ⟨j,hij.symm,mem_singleton.mp (hi ▸ hz)⟩)
    simpa [hi] using h
  have hBlock (i j : Fin 3) (ε : Bool) (hij : i≠j) (hAv : Av i j ε) :
      ∃ d∈U, Row d={a,x i,x j} ∧ ¬G.Adj d (mark ε) := by
    let k := mark ε
    let R : Finset V := {b,x i,x j}
    let P := (B\{k})∪R
    have hkB : k∈B := hmB' ε
    have hRC : R.card=3 := by
      have he : x i≠x j := fun e=>hij (hx e)
      simp [R,(hxb i).symm,(hxb j).symm,he]
    have hDis : Disjoint B R := Finset.disjoint_left.mpr (by
      intro w hw hR
      have he : w=b ∨ w=x i ∨ w=x j := by simpa [R] using hR
      exact he.elim (fun e=>hAOut hbA (e ▸ hw))
        (fun he=>he.elim (fun e=>hAOut (hxA i) (e ▸ hw)) (fun e=>hAOut (hxA j) (e ▸ hw))))
    have hkP : k∉P := by
      have hkr : k∉R := fun h=>Finset.disjoint_left.mp hDis hkB h
      simp [P,hkr]
    have hNotP {w : V} (hw : w∈A) (hwb : w≠b) (hwi : w≠x i) (hwj : w≠x j) :
        w∉P := by simp [P,R,hAOut hw,hwb,hwi,hwj]
    have hlP (d : Fin 3) : l d∉P := by
      have h1 : l d≠b := fun e=>hlA d (e ▸ hbA)
      have h2 : l d≠x i := fun e=>hlA d (e ▸ hxA i)
      have h3 : l d≠x j := fun e=>hlA d (e ▸ hxA j)
      simp [P,R,hlB d,h1,h2,h3]
    have hGet (d e : Fin 3) (hd : d=i ∨ d=j) (he : e=i ∨ e=j) (hne : d≠e)
        (hw : E d e ∨ G.Adj (x d) k) : 2≤(cutNbrs G (x d)\P).card := by
      rcases hw with ⟨z,hz⟩|had
      · obtain ⟨hze,hzM⟩ := mem_erase.mp hz
        obtain ⟨hzN,hzA⟩ := mem_inter.mp hzM
        have hzd := (mem_cutNbrs.mp hzN).ne.symm
        have hzb : z≠b := fun e=>hBno d (e ▸ (mem_cutNbrs.mp hzN).symm)
        have hzi : z≠x i := by
          rcases hd with rfl|hd
          · exact hzd
          · exact he.elim (fun e=>e ▸ hze) (fun e=>(hne (hd.trans e.symm)).elim)
        have hzj : z≠x j := by
          rcases hd with hd|rfl
          · exact he.elim (fun e=>(hne (hd.trans e.symm)).elim) (fun e=>e ▸ hze)
          · exact hzd
        exact ordClose_count_two_witnesses G P (x d) (hlP d) (hNotP hzA hzb hzi hzj)
          (fun e=>hlA d (e ▸ hzA)) (hxl d) (mem_cutNbrs.mp hzN)
      · exact ordClose_count_two_witnesses G P (x d) (hlP d) hkP
          (fun e=>hlB d (e ▸ hkB)) (hxl d) had
    have hNew (z : V) (hz : z∈R) : 2≤(cutNbrs G z\P).card := by
      have hbP := ordClose_count_two_witnesses G P b
        (hNotP hsbA hbSb.ne.symm (hNoSb i).symm (hNoSb j).symm)
        hkP (fun e=>hAOut hsbA (e ▸ hkB)) hbSb (hmF ε)
      have he : z=b ∨ z=x i ∨ z=x j := by simpa [R] using hz
      exact he.elim (fun e=>e.symm ▸ hbP)
        (fun he=>he.elim (fun e=>e.symm ▸ hGet i j (Or.inl rfl) (Or.inr rfl) hij hAv.1)
          (fun e=>e.symm ▸ hGet j i (Or.inr rfl) (Or.inl rfl) hij.symm hAv.2))
    obtain ⟨d,hd,hBad⟩ := odd_retain_one_add_three_some_old_row_failure G B R hF hBs hDis hRC hkB hNew
    have hdB := (mem_sdiff.mp hd).1
    have hdK : d≠k := fun he=>(mem_sdiff.mp hd).2 (mem_singleton.mpr he)
    have hd3 := hB3 d hdB
    have hDU : d∈U := by
      by_contra hn
      by_cases hT : d∈T
      · have he : d=k ∨ d=mark (!ε) := by
          cases ε
          · simpa [k,mark,T] using hT
          · simpa [k,mark,T,or_comm] using hT
        have eh := he.resolve_left hdK
        have hAdj : G.Adj d k := eh.symm ▸ (hmAdj ε).symm
        rw [if_pos hAdj] at hBad
        by_cases hp : G.Adj d (x i)∧G.Adj d (x j)
        · have h4 := ordClose_four_outside G B d b sb (x i) (x j) hbSb.ne
            (hxb i).symm (hxb j).symm (hNoSb i).symm (hNoSb j).symm (fun e=>hij (hx e))
            (hAOut hbA) (hAOut hsbA) (hAOut (hxA i)) (hAOut (hxA j))
            (mem_cutNbrs.mp (mem_sdiff.mp (hOutB.symm ▸ hT)).1).symm (mem_cutNbrs.mp (hSbT hT)).symm
            hp.1 hp.2
          have hL := ordClose_loss_three G B d b (x i) (x j)
          change ((cutNbrs G d\B)∩R).card≤3 at hL
          omega
        · have hL := ordClose_loss_le_two G B d b (x i) (x j) (Or.inr (not_and_or.mp hp))
          change ((cutNbrs G d\B)∩R).card≤2 at hL
          omega
      · have hK : d∉K := fun h=>(mem_union.mp h).elim hn hT
        have hR := hRegNo d (mem_sdiff.mpr ⟨hdB,hK⟩)
        have hPair : ¬(G.Adj d (x i)∧G.Adj d (x j)) :=
          fun h=>hNoCommon d (mem_sdiff.mpr ⟨hdB,hK⟩) i j hij h.1 h.2
        have hL := ordClose_loss_regular G B d b (x i) (x j) hR.2 hPair
        change ((cutNbrs G d\B)∩R).card≤1 at hL
        omega
    have hdNoB : ¬G.Adj d b := by
      intro he
      have h : d∈T := hKB ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,hdB⟩
      exact Finset.disjoint_left.mp hMarkDis hDU h
    have hL := ordClose_loss_le_two G B d b (x i) (x j) (Or.inl hdNoB)
    change ((cutNbrs G d\B)∩R).card≤2 at hL
    have h3' : (Row d).card=3 := by change (cutNbrs G d\B).card=3; omega
    have hNoK : ¬G.Adj d k := by
      intro h
      rw [if_pos h] at hBad
      omega
    have hBoth : G.Adj d (x i)∧G.Adj d (x j) := by
      by_contra hn
      have hl := ordClose_loss_regular G B d b (x i) (x j) hdNoB hn
      change ((cutNbrs G d\B)∩R).card≤1 at hl
      omega
    have hdA : G.Adj d a := (mem_cutNbrs.mp (mem_inter.mp (hKA.symm ▸ hDU :
      d∈cutNbrs G a∩B)).1).symm
    have hEq : Row d={a,x i,x j} := by
      symm
      apply eq_of_subset_of_card_le
      · intro w hw
        rw [mem_insert,mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hdA,hAOut haA⟩
        · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hBoth.1,hAOut (hxA i)⟩
        · exact mem_sdiff.mpr ⟨mem_cutNbrs.mpr hBoth.2,hAOut (hxA j)⟩
      · have hne : x i≠x j := fun he=>hij (hx he)
        simp [h3',(hxa i).symm,(hxa j).symm,hne]
    exact ⟨d,hDU,hEq,hNoK⟩