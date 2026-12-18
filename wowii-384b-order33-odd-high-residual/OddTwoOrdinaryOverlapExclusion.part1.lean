import OddTwoOrdinaryDifferentMarks

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An exact effective-row accounting identity when a site is retained and
an arbitrary distinct pool is newly omitted. No other old rows are altered. -/
theorem odd_retain_one_add_pool_exact_row
    (G : SimpleGraph V) (B R : Finset V) {k : V} (hk : k∈B) (hnk : k∉R) (w : V) :
    (cutNbrs G w\((B\{k})∪R)).card+((cutNbrs G w\B)∩R).card=
      (cutNbrs G w\B).card+(by classical exact if G.Adj w k then 1 else 0) := by
  classical
  let N := cutNbrs G w\B
  let K : Finset V := if G.Adj w k then {k} else ∅
  have hEq : cutNbrs G w\((B\{k})∪R)=(N\R)∪K := by
    ext z
    by_cases hzk : z=k
    · subst z
      by_cases ha : G.Adj w k <;> simp [N,K,hk,hnk,mem_cutNbrs,ha]
    · simp only [N,K,mem_sdiff,mem_union,mem_singleton,hzk,not_false_eq_true,and_true]
      by_cases ha : G.Adj w k <;> simp [ha,hzk]
      all_goals tauto
  have hDis : Disjoint (N\R) K := by
    apply Finset.disjoint_left.mpr
    intro z hz hK
    by_cases ha : G.Adj w k
    · have he : z=k := by simpa [K,ha] using hK
      subst z
      exact (mem_sdiff.mp (mem_sdiff.mp hz).1).2 hk
    · simp [K,ha] at hK
  have hKc : K.card=(by classical exact if G.Adj w k then 1 else 0) := by
    by_cases ha : G.Adj w k <;> simp [K,ha]
  rw [hEq,card_union_of_disjoint hDis,hKc]
  have h := card_sdiff_add_card_inter N R
  change (N\R).card+_+(N∩R).card=N.card+_
  omega

/-- Retaining one original omission and adding three new sites, all with
two retained witnesses, must create a precise deficit at an old site. -/
theorem odd_retain_one_add_three_some_old_row_failure
    (G : SimpleGraph V) (B R : Finset V) (hF : Fails G)
    (hB : B.card+2=((countSet G).card+1)/2)
    (hBR : Disjoint B R) (hR : R.card=3) {k : V} (hk : k∈B)
    (hNew : ∀ w∈R,2≤(cutNbrs G w\((B\{k})∪R)).card) :
    ∃ w∈B\{k},
      (cutNbrs G w\B).card+(by classical exact if G.Adj w k then 1 else 0)<
        ((cutNbrs G w\B)∩R).card+2 := by
  classical
  let P := (B\{k})∪R
  have hCard : P.card=B.card+2 := by
    change ((B\{k})∪R).card=_
    rw [card_union_of_disjoint (hBR.mono_left sdiff_subset),hR,
      card_sdiff_of_subset (singleton_subset_iff.mpr hk),card_singleton]
    have hPos := card_pos.mpr ⟨k,hk⟩
    omega
  by_contra h
  apply hF
  refine ⟨P,?_,(hCard.trans hB).ge⟩
  intro w hw
  have h2 : 2≤(cutNbrs G w\P).card := by
    rcases mem_union.mp hw with hOld|hRw
    · have hNot : ¬((cutNbrs G w\B).card+(if G.Adj w k then 1 else 0)<
          ((cutNbrs G w\B)∩R).card+2) := fun he=>h ⟨w,hOld,he⟩
      have hLe := Nat.le_of_not_gt hNot
      have hEq := odd_retain_one_add_pool_exact_row G B R hk
        (fun hh=>Finset.disjoint_left.mp hBR hk hh) w
      change (cutNbrs G w\P).card+_=_ at hEq
      omega
    · exact hNew w hRw
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (by omega : 1<(cutNbrs G w\P).card)
  exact ⟨x,y,(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2,hne,
    mem_cutNbrs.mp (mem_sdiff.mp hx).1,mem_cutNbrs.mp (mem_sdiff.mp hy).1⟩

#print axioms odd_retain_one_add_pool_exact_row
#print axioms odd_retain_one_add_three_some_old_row_failure
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem overlap_count_two_witnesses (G : SimpleGraph V) (P : Finset V)
    (w : V) {u v : V} (hu : u∉P) (hv : v∉P) (hne : u≠v)
    (hwu : G.Adj w u) (hwv : G.Adj w v) : 2≤(cutNbrs G w\P).card :=
  one_lt_card.mpr ⟨u,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwu,hu⟩,
    v,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwv,hv⟩,hne⟩

private theorem overlap_loss_three (G : SimpleGraph V) (B : Finset V) (w a x z : V) :
    ((cutNbrs G w\B)∩({a,x,z}:Finset V)).card≤3 := by
  apply (card_le_card inter_subset_right).trans
  exact (card_insert_le _ _).trans (by
    have h := card_insert_le x ({z}:Finset V)
    rw [card_singleton] at h
    omega)

private theorem overlap_loss_le_two (G : SimpleGraph V) (B : Finset V) (w a x z : V)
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

private theorem overlap_loss_regular (G : SimpleGraph V) (B : Finset V) (w a x z : V)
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

private theorem overlap_four_outside (G : SimpleGraph V) (B : Finset V) (w a b x z : V)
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

/-- In the first overlap swap, the other mark of the entrant fragile is
safe and all ordinary old rows are safe. The unpaired mark is forced to
be a three-row blocker disconnected from the retained site. -/
theorem odd_overlap_first_swap_forces_unpaired
    (G : SimpleGraph V) (B : Finset V) (hF : Fails G)
    (hB : B.card+2=((countSet G).card+1)/2)
    {a x z k r u : V} (ha : a∉B) (hx : x∉B) (hz : z∉B)
    (hax : a≠x) (haz : a≠z) (hxz : x≠z) (hk : k∈B)
    (hClean : ∀ w∈B,3≤(cutNbrs G w\B).card)
    (hReg : ∀ w∈B,w≠k → w≠r → w≠u →
      ¬G.Adj w a ∧ ¬(G.Adj w x ∧ G.Adj w z))
    (hrk : G.Adj r k) (hRA : G.Adj r x → G.Adj r z → 4≤(cutNbrs G r\B).card)
    (hua : ¬G.Adj u a)
    (hNew : ∀ w∈({a,x,z}:Finset V),2≤(cutNbrs G w\((B\{k})∪({a,x,z}:Finset V))).card) :
    (cutNbrs G u\B).card=3 ∧ G.Adj u x ∧ G.Adj u z ∧ ¬G.Adj u k := by
  classical
  let R : Finset V := {a,x,z}
  have hRC : R.card=3 := by simp [R,hax,haz,hxz]
  have hD : Disjoint B R := Finset.disjoint_left.mpr (by
    intro w hw hwr
    have he : w=a ∨ w=x ∨ w=z := by simpa [R] using hwr
    exact he.elim (fun e=>ha (e ▸ hw))
      (fun hh=>hh.elim (fun e=>hx (e ▸ hw)) (fun e=>hz (e ▸ hw))))
  obtain ⟨w,hw,hBad⟩ := odd_retain_one_add_three_some_old_row_failure G B R hF hB hD hRC hk hNew
  have hwB := (mem_sdiff.mp hw).1
  have hwK : w≠k := fun e=>(mem_sdiff.mp hw).2 (mem_singleton.mpr e)
  have h3 := hClean w hwB
  have hWu : w=u := by
    by_contra hn
    by_cases hr : w=r
    · subst w
      rw [if_pos hrk] at hBad
      by_cases hp : G.Adj r x ∧ G.Adj r z
      · have hl := overlap_loss_three G B r a x z
        have h4 := hRA hp.1 hp.2
        change ((cutNbrs G r\B)∩R).card≤3 at hl
        omega
      · have hh := not_and_or.mp hp
        have hl := overlap_loss_le_two G B r a x z (Or.inr hh)
        change ((cutNbrs G r\B)∩R).card≤2 at hl
        omega
    · obtain ⟨hOne,hP⟩ := hReg w hwB hwK hr hn
      have hl := overlap_loss_regular G B w a x z hOne hP
      change ((cutNbrs G w\B)∩R).card≤1 at hl
      omega
  subst w
  have hl := overlap_loss_le_two G B u a x z (Or.inl hua)
  change ((cutNbrs G u\B)∩R).card≤2 at hl
  have hU3 : (cutNbrs G u\B).card=3 := by omega
  have hUedge : ¬G.Adj u k := by
    intro he
    rw [if_pos he] at hBad
    omega
  have hUxy : G.Adj u x ∧ G.Adj u z := by
    by_contra hn
    have hL := overlap_loss_regular G B u a x z hua hn
    change ((cutNbrs G u\B)∩R).card≤1 at hL
    omega
  exact ⟨hU3,hUxy.1,hUxy.2,hUedge⟩

#print axioms odd_overlap_first_swap_forces_unpaired
end Wowii384b.Kernel

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The explicit one-point overlap form is impossible in an actual
ordinary-only canonical order-33 candidate. -/
theorem odd_order33_t31_h29_two_ordinary_single_overlap_impossible
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    (hNoFour : ∀ f∈oddEffectiveFragile G c q,(cutNbrs G f).card≠4)
    {a b m u v : V} (ha : a∈oddEffectiveFragile G c q) (hb : b∈oddEffectiveFragile G c q)
    (hab : a≠b) (hma : triangleCount G a=2) (hmb : triangleCount G b=3)
    (hmu : m≠u) (hmv : m≠v) (huv : u≠v)
    (hKA : cutNbrs G a∩highSide G c (!q)={m,u})
    (hKB : cutNbrs G b∩highSide G c (!q)={m,v}) : False := by
  classical
  let A := highSide G c q
  let B := highSide G c (!q)
  let K : Finset V := {m,u,v}
  let T : Finset V := {m,v}
  let U : Finset V := {m,u}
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
    exact overlap_count_two_witnesses G P w hx hy hne hwa hwb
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
  have hABPair (w : V) (W : Finset V)
      (hW : cutNbrs G w∩B=W) (hWC : W.card=2) (hR : (cutNbrs G w\A).card=2) :
      cutNbrs G w\A=W := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨ht1,ht2⟩ := mem_inter.mp (hW.symm ▸ ht)
      exact mem_sdiff.mpr ⟨ht1,hBOut ht2⟩
    · rw [hR,hWC]
  have haOut := hABPair a U hKA (by simp [U,hmu]) haRow
  have hbOut := hABPair b T hKB (by simp [T,hmv]) hbRow
  have haIn : (cutNbrs G a∩A).card=1 := by
    have h := card_sdiff_add_card_inter (cutNbrs G a) A
    have hda := hD a ha
    omega
  have hbIn : (cutNbrs G b∩A).card=1 := by
    have h := card_sdiff_add_card_inter (cutNbrs G b) A
    have hdb := hD b hb
    omega
  obtain ⟨sa,hsa⟩ := card_eq_one.mp haIn
  obtain ⟨sb,hsb⟩ := card_eq_one.mp hbIn
  have hsaA := (mem_inter.mp (hsa.symm ▸ mem_singleton_self sa : sa∈cutNbrs G a∩A)).2
  have hsbA := (mem_inter.mp (hsb.symm ▸ mem_singleton_self sb : sb∈cutNbrs G b∩A)).2
  have hbSa : G.Adj a sa := mem_cutNbrs.mp
    (mem_inter.mp (hsa.symm ▸ mem_singleton_self sa : sa∈cutNbrs G a∩A)).1
  have hbSb : G.Adj b sb := mem_cutNbrs.mp
    (mem_inter.mp (hsb.symm ▸ mem_singleton_self sb : sb∈cutNbrs G b∩A)).1
  have hsaB : sa≠b := fun e=>hNotAB (e ▸ hbSa)
  have hsbA' : sb≠a := fun e=>hNotAB (e ▸ hbSb).symm
  have hmB : m∈B := (mem_inter.mp (hKA.symm ▸ (by simp [U] : m∈U))).2
  have huB : u∈B := (mem_inter.mp (hKA.symm ▸ (by simp [U] : u∈U))).2
  have hvB : v∈B := (mem_inter.mp (hKB.symm ▸ (by simp [T] : v∈T))).2
  have hmaAdj : G.Adj m a := (mem_cutNbrs.mp
    (mem_inter.mp (hKA.symm ▸ (by simp [U] : m∈U))).1).symm
  have hmbAdj : G.Adj m b := (mem_cutNbrs.mp
    (mem_inter.mp (hKB.symm ▸ (by simp [T] : m∈T))).1).symm
  have hua : G.Adj u a := (mem_cutNbrs.mp
    (mem_inter.mp (hKA.symm ▸ (by simp [U] : u∈U))).1).symm
  have hvb : G.Adj v b := (mem_cutNbrs.mp
    (mem_inter.mp (hKB.symm ▸ (by simp [T] : v∈T))).1).symm
  have hub : ¬G.Adj u b := by
    intro he
    have h : u∈T := hKB ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,huB⟩
    simp [T,hmu.symm,huv] at h
  have hva : ¬G.Adj v a := by
    intro he
    have h : v∈U := hKA ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr he.symm,hvB⟩
    simp [U,hmv.symm,huv.symm] at h
  have hKS : K⊆B := by
    intro w hw
    have he : w=m ∨ w=u ∨ w=v := by simpa [K] using hw
    exact he.elim (fun e=>e.symm ▸ hmB)
      (fun h=>h.elim (fun e=>e.symm ▸ huB) (fun e=>e.symm ▸ hvB))
  have hKC : K.card=3 := by simp [K,hmu,hmv,huv]
  have hSaW (w s : V) (P : Finset V) (hs : s∈A) (hPS : P⊆B)
      (hi : cutNbrs G w∩A={s}) (ho : cutNbrs G w\A=P) :
      (oddEdgePairs G (cutNbrs G w)).card=(oddEdgePairs G P).card+(cutNbrs G s∩P).card := by
    have hN : cutNbrs G w=({s}:Finset V)∪P := by rw [←hi,←ho,union_comm,sdiff_union_inter]
    have hDis : Disjoint ({s}:Finset V) P := by
      apply Finset.disjoint_left.mpr
      intro t ht hp
      exact hAOut (mem_singleton.mp ht ▸ hs) (hPS hp)
    have hOne : (oddEdgePairs G ({s}:Finset V)).card=0 := by
      exact Nat.eq_zero_of_le_zero ((odd_edgePairs_card_le_choose G _).trans_eq (by simp))
    rw [hN,odd_edgePairs_card_union G _ _ hDis,hOne,zero_add,sum_singleton]
  have hUS : U⊆B := by intro w hw; exact hKS (by simpa [U,K] using (show w=m ∨ w=u ∨ w=v from
    (by simpa [U] using hw : w=m ∨ w=u).imp_right Or.inl))
  have hTS : T⊆B := by intro w hw; exact hKS (by simpa [T,K] using (show w=m ∨ w=u ∨ w=v from
    (by simpa [T] using hw : w=m ∨ w=v).imp_right Or.inr))
  have haForm : (if G.Adj m u then 1 else 0)+(cutNbrs G sa∩U).card=2 := by
    have hh := hSaW a sa U hsaA hUS hsa haOut
    rw [←odd_triangleCount_eq_edgePairs,hma,odd_two_vertex_edgePairs_card G hmu] at hh
    exact hh.symm
  have hbForm : (if G.Adj m v then 1 else 0)+(cutNbrs G sb∩T).card=3 := by
    have hh := hSaW b sb T hsbA hTS hsb hbOut
    rw [←odd_triangleCount_eq_edgePairs,hmb,odd_two_vertex_edgePairs_card G hmv] at hh
    exact hh.symm
  have hbMeet : (cutNbrs G sb∩T).card≤2 :=
    (card_le_card inter_subset_right).trans_eq (by simp [T,hmv])
  have hmvAdj : G.Adj m v := by
    by_contra h
    rw [if_neg h] at hbForm
    omega
  have hsBT : T⊆cutNbrs G sb := by
    have h2 : (cutNbrs G sb∩T).card=2 := by rw [if_pos hmvAdj] at hbForm; omega
    have hEq := eq_of_subset_of_card_le (inter_subset_right : cutNbrs G sb∩T⊆T)
      (by simp [T,hmv,h2])
    intro w hw
    exact (mem_inter.mp (hEq.symm ▸ hw)).1
  have hsm : G.Adj sb m := mem_cutNbrs.mp (hsBT (by simp [T]))
  have hsv : G.Adj sb v := mem_cutNbrs.mp (hsBT (by simp [T]))
  have hsaU (h : ¬G.Adj m u) : U⊆cutNbrs G sa := by
    have h2 : (cutNbrs G sa∩U).card=2 := by rw [if_neg h] at haForm; omega
    have hEq := eq_of_subset_of_card_le (inter_subset_right : cutNbrs G sa∩U⊆U)
      (by simp [U,hmu,h2])
    intro w hw
    exact (mem_inter.mp (hEq.symm ▸ hw)).1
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
  have hRegNo (w : V) (hw : w∈B\K) : ¬G.Adj w a ∧ ¬G.Adj w b := by
    obtain ⟨hwB,hwK⟩ := mem_sdiff.mp hw
    constructor
    · intro h
      have he : w∈U := hKA ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwB⟩
      exact hwK (by simp [K,U] at he ⊢; exact he.imp_right Or.inl)
    · intro h
      have he : w∈T := hKB ▸ mem_inter.mpr ⟨mem_cutNbrs.mpr h.symm,hwB⟩
      exact hwK (by simp [K,T] at he ⊢; exact he.imp_right Or.inr)
  have hReg (w : V) (hw : w∈B\K) (z : V) (hz : z∈A) (had : G.Adj z w) :
      3≤(cutNbrs G z\A).card := by
    obtain ⟨hna,hnb⟩ := hRegNo w hw
    exact hA3 z hz (fun e=>hna (e ▸ had.symm)) (fun e=>hnb (e ▸ had.symm))
  obtain ⟨hRegIso,hNoCommon⟩ := odd_split_supports_regular_small_restrictions
    G A B K hAB hAO hF hAs x y l hx hy hl hxA hyB hlA hlB hL hReg
  let M := fun i : Fin 3=>cutNbrs G (x i)∩A
  let W := fun i : Fin 3=>cutNbrs G (x i)∩K
  let E := fun i j : Fin 3=>((M i).erase (x j)).Nonempty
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