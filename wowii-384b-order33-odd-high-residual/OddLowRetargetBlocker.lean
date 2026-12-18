import OddOrdinaryTwoFreshBound

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replacing some original sites by independent exact two-neighbor sites forces
the row-three obstruction to avoid every released site, even in its adjacency
row. The pair itself must avoid the two supports of each new site. -/
theorem odd_pair_blocker_after_low_retarget
    (G : SimpleGraph V) (B Y L : Finset V) (hBase : CanOmit G B)
    (hB : B.card+2=((countSet G).card+1)/2) (hf : Fails G)
    {u v : V} (hu : u∉B) (hv : v∉B) (huL : u∉L) (hvL : v∉L) (hne : u≠v)
    (hY : Y⊆B) (hBL : Disjoint B L) (hCard : Y.card=L.card)
    (hLow : ∀ l∈L, ∃ x y, x∉B ∧ x∉L ∧ x≠u ∧ x≠v ∧ y∈Y ∧
      cutNbrs G l={x,y})
    (hNew : ∀ x∈({u,v}:Finset V), 1<((cutNbrs G x\B)\({u,v}:Finset V)).card)
    (hNoFragile : ∀ w∈B, (cutNbrs G w\B).card=2 → ¬G.Adj w u ∧ ¬G.Adj w v) :
    ∃ w∈B\Y, (cutNbrs G w\B).card=3 ∧ G.Adj w u ∧ G.Adj w v ∧
      Disjoint (cutNbrs G w) Y := by
  classical
  let P := (B\Y)∪L
  have hPL (l : V) (hl : l∈L) {w : V} (hw : w∈B\Y ∨ w=u ∨ w=v) :
      ¬G.Adj w l := by
    obtain ⟨x,y,hxB,_,hxu,hxv,hyY,hlN⟩ := hLow l hl
    intro had
    have hwN := mem_cutNbrs.mpr had.symm
    rw [hlN,mem_insert,mem_singleton] at hwN
    rcases hw with hw|rfl|rfl
    · rcases hwN with rfl|rfl
      · exact hxB (mem_sdiff.mp hw).1
      · exact (mem_sdiff.mp hw).2 hyY
    · exact hwN.elim (fun e=>hxu e.symm) (fun e=>hu (e ▸ hY hyY))
    · exact hwN.elim (fun e=>hxv e.symm) (fun e=>hv (e ▸ hY hyY))
  have hPreserve (w : V) (hw : w∈B\Y ∨ w=u ∨ w=v) : (cutNbrs G w\B)⊆cutNbrs G w\P := by
    intro z hz
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,?_⟩
    intro hzP
    rcases mem_union.mp hzP with hzB|hzL
    · exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hzB).1
    · exact hPL z hzL hw (mem_cutNbrs.mp (mem_sdiff.mp hz).1)
  have hStrict (w : V) (hw : w∈B\Y) {y : V} (hy : y∈Y) (had : G.Adj w y) :
      (cutNbrs G w\B).card < (cutNbrs G w\P).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hPreserve w (Or.inl hw),?_⟩
    intro he
    have hyP : y∉P := by
      intro hh
      rcases mem_union.mp hh with hh|hh
      · exact (mem_sdiff.mp hh).2 hy
      · exact Finset.disjoint_left.mp hBL (hY hy) hh
    exact (mem_sdiff.mp (he.symm ▸ (mem_sdiff.mpr ⟨mem_cutNbrs.mpr had,hyP⟩ :
      y∈cutNbrs G w\P))).2 (hY hy)
  have hPCard : P.card=B.card := by
    have hd : Disjoint (B\Y) L := hBL.mono_left sdiff_subset
    rw [show P=(B\Y)∪L from rfl,card_union_of_disjoint hd,card_sdiff_of_subset hY,←hCard]
    exact Nat.sub_add_cancel (card_le_card hY)
  have hPBase : CanOmit G P := by
    intro w hw
    rcases mem_union.mp hw with hWB|hWL
    · obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hBase w (mem_sdiff.mp hWB).1
      have h1 := hPreserve w (Or.inl hWB) (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩)
      have h2 := hPreserve w (Or.inl hWB) (mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩)
      exact ⟨a,b,(mem_sdiff.mp h1).2,(mem_sdiff.mp h2).2,hab,hwa,hwb⟩
    · obtain ⟨x,y,hxB,hxL,_,_,hyY,hwN⟩ := hLow w hWL
      have hxP : x∉P := by
        intro hh
        exact (mem_union.mp hh).elim (fun hh=>hxB (mem_sdiff.mp hh).1) hxL
      have hyP : y∉P := by
        intro hh
        exact (mem_union.mp hh).elim (fun hh=>(mem_sdiff.mp hh).2 hyY)
          (fun hh=>Finset.disjoint_left.mp hBL (hY hyY) hh)
      have hxAdj : G.Adj w x := mem_cutNbrs.mp (by rw [hwN]; simp)
      have hyAdj : G.Adj w y := mem_cutNbrs.mp (by rw [hwN]; simp)
      exact ⟨x,y,hxP,hyP,fun e=>hxB (e ▸ hY hyY),hxAdj,hyAdj⟩
  have huP : u∉P := fun hh=>(mem_union.mp hh).elim (fun hh=>hu (mem_sdiff.mp hh).1) huL
  have hvP : v∉P := fun hh=>(mem_union.mp hh).elim (fun hh=>hv (mem_sdiff.mp hh).1) hvL
  have hPNew (z : V) (hz : z∈({u,v}:Finset V)) :
      1<((cutNbrs G z\P)\({u,v}:Finset V)).card := by
    have hz' : z=u ∨ z=v := by simpa using hz
    apply (hNew z hz).trans_le (card_le_card ?_)
    intro a ha
    exact mem_sdiff.mpr ⟨hPreserve z (Or.inr hz') (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  have hPOld (w : V) (hw : w∈P) (hw2 : (cutNbrs G w\P).card=2) :
      ¬G.Adj w u ∧ ¬G.Adj w v := by
    rcases mem_union.mp hw with hw|hw
    · have hMono := card_le_card (hPreserve w (Or.inl hw))
      obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hBase w (mem_sdiff.mp hw).1
      have hLower : 1<(cutNbrs G w\B).card := one_lt_card.mpr
        ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
          b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩
      exact hNoFragile w (mem_sdiff.mp hw).1 (by omega)
    · exact ⟨fun had=>hPL w hw (Or.inr (Or.inl rfl)) had.symm,
        fun had=>hPL w hw (Or.inr (Or.inr rfl)) had.symm⟩
  obtain ⟨w,hw,hw3,hwU,hwV⟩ := odd_eligible_pair_requires_original_three G P hPBase
    (hPCard ▸ hB) hf huP hvP hne hPNew hPOld
  have hwBY : w∈B\Y := (mem_union.mp hw).resolve_right
    (fun hl=>hPL w hl (Or.inr (Or.inl rfl)) hwU.symm)
  have hMono := card_le_card (hPreserve w (Or.inl hwBY))
  obtain ⟨a,b,ha,hb,hab,hwa,hwb⟩ := hBase w (mem_sdiff.mp hwBY).1
  have hLower : 1<(cutNbrs G w\B).card := one_lt_card.mpr
    ⟨a,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwa,ha⟩,
      b,mem_sdiff.mpr ⟨mem_cutNbrs.mpr hwb,hb⟩,hab⟩
  have hwB3 : (cutNbrs G w\B).card=3 := by
    by_contra he
    exact (hNoFragile w (mem_sdiff.mp hwBY).1 (by omega)).1 hwU
  refine ⟨w,hwBY,hwB3,hwU,hwV,Finset.disjoint_left.mpr ?_⟩
  intro y hyN hyY
  have hlt := hStrict w hwBY hyY (mem_cutNbrs.mp hyN)
  omega

#print axioms odd_pair_blocker_after_low_retarget

/-- On the actual residual, the only possible blocker of an eligible pair is
outside, and nonadjacent to, every opposite support whose own A-support is
not one of the two entrants. This does not assume a degree-four count. -/
theorem odd_order33_t31_h29_retargeted_pair_blocker
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : V→Bool)
    (hMax : ∀ d,cutScore G d≤cutScore G c) (q : Bool) (hA : (highSide G c q).card=15)
    {u v : V} (hu : u∈highSide G c q) (hv : v∈highSide G c q) (hne : u≠v)
    (hNew : ∀ z∈({u,v}:Finset V),
      1<((cutNbrs G z\highSide G c (!q))\({u,v}:Finset V)).card)
    (hNoFragile : ∀ w∈oddEffectiveFragile G c (!q), ¬G.Adj w u ∧ ¬G.Adj w v) :
    ∃ x y l : Fin 3→V, Function.Injective l ∧ univ.image l=lowTwo G ∧
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i,x i∈highSide G c q) ∧ (∀ i,y i∈highSide G c (!q)) ∧
      (∀ i,G.Adj (x i) (y i)) ∧ (∀ i,cutNbrs G (l i)={x i,y i}) ∧
      ∃ w∈highSide G c (!q), (cutNbrs G w\highSide G c (!q)).card=3 ∧
        G.Adj w u ∧ G.Adj w v ∧
        ∀ i, x i≠u → x i≠v → w≠y i ∧ ¬G.Adj w (y i) := by
  classical
  obtain ⟨x,y,l,hl,hi,hx,hy,hxS,hyS,hxy,hL,_⟩ :=
    odd_order33_t31_h29_disjoint_split_supports G hc hShape hn hh ht hF c hMax q hA
  let A := highSide G c q
  let B := highSide G c (!q)
  let I := (univ:Finset (Fin 3)).filter (fun i=>x i≠u ∧ x i≠v)
  let Y := I.image y
  let L := I.image l
  have hAB := highSides_disjoint G c q
  have hAC : A.card=15 := hA
  have hBC : B.card=14 := by
    have he := highSide_card_add G c q
    change A.card+B.card=_ at he
    omega
  have hBs : B.card+2=((countSet G).card+1)/2 := by omega
  have hYL : Y.card=L.card := by
    change (I.image y).card=(I.image l).card
    rw [card_image_of_injective _ hy,card_image_of_injective _ hl]
  have hYS : Y⊆B := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hyS i
  have hLL : L⊆lowTwo G := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hi ▸ mem_image_of_mem l (mem_univ i)
  have hHighLow (z : V) (hzH : z∈highVertices G) : z∉L := by
    intro hzL
    have hD := mem_lowTwo.mp (hLL hzL)
    have hHigh := mem_highVertices.mp hzH
    omega
  have hBL : Disjoint B L := Finset.disjoint_left.mpr
    (fun w hw=>hHighLow w (highSide_mem.mp hw).1)
  have hNS (w : V) (hw : w∈L) : ∃ z t, z∉B ∧ z∉L ∧ z≠u ∧ z≠v ∧
      t∈Y ∧ cutNbrs G w={z,t} := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact ⟨x i,y i,fun hb=>Finset.disjoint_left.mp hAB (hxS i) hb,
      hHighLow _ (highSide_mem.mp (hxS i)).1, (mem_filter.mp hi).2.1,
      (mem_filter.mp hi).2.2,mem_image_of_mem y hi,hL i⟩
  obtain ⟨w,hw,h3,hwU,hwV,hwY⟩ := odd_pair_blocker_after_low_retarget G B Y L
    (highSide_omit G c hMax (!q)) hBs hF
    (fun hb=>Finset.disjoint_left.mp hAB hu hb)
    (fun hb=>Finset.disjoint_left.mp hAB hv hb)
    (hHighLow _ (highSide_mem.mp hu).1) (hHighLow _ (highSide_mem.mp hv).1)
    hne hYS hBL hYL hNS hNew (fun z hz h2=>hNoFragile z (mem_filter.mpr ⟨hz,h2⟩))
  refine ⟨x,y,l,hl,hi,hx,hy,hxS,hyS,hxy,hL,w,(mem_sdiff.mp hw).1,h3,hwU,hwV,?_⟩
  intro i hiu hiv
  have hyi : y i∈Y := mem_image_of_mem y (mem_filter.mpr ⟨mem_univ _,hiu,hiv⟩)
  exact ⟨fun e=>(mem_sdiff.mp hw).2 (e.symm ▸ hyi),
    fun ha=>Finset.disjoint_left.mp hwY (mem_cutNbrs.mpr ha) hyi⟩

#print axioms odd_order33_t31_h29_retargeted_pair_blocker
end Wowii384b.Kernel
