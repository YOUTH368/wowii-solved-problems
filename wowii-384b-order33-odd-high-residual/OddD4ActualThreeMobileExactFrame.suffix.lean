/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

structure OddP3StateProjection (G : SimpleGraph V) (c : OddMaxColoring G)
    (b : Bool) (t x y : V) where
  d0 : OddMaxColoring G
  d1 : OddMaxColoring G
  d2 : OddMaxColoring G
  d3 : OddMaxColoring G
  r0 : (oddD4FlipGraph G).Reachable c d0
  r1 : (oddD4FlipGraph G).Reachable c d1
  r2 : (oddD4FlipGraph G).Reachable c d2
  r3 : (oddD4FlipGraph G).Reachable c d3
  s0 : oddD4State G c d0 b={t}
  s1 : oddD4State G c d1 b={t,x}
  s2 : oddD4State G c d2 b={x}
  s3 : oddD4State G c d3 b={x,y}
  a0 : oddD4Ties G d0.1={x}
  a1 : oddD4Ties G d1.1={t,x}
  a2 : oddD4Ties G d2.1={t,y}
  a3 : oddD4Ties G d3.1={y}

theorem odd_t31_h29_three_mobile_exact_path_frame
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : (oddD4Mobile G c).card=3) :
    ∃ (b : Bool) (t x y : V), t≠x ∧ t≠y ∧ x≠y ∧
      G.Adj x t ∧ G.Adj y t ∧ ¬G.Adj x y ∧
      oddD4Mobile G c={t,x,y} ∧ Nonempty (OddP3StateProjection G c b t x y) := by
  classical
  let b := true
  have hLev := odd_t31_h29_three_mobile_inner_levels G hc hShape hn hh ht hF c hM b
  obtain ⟨p,q,hBridge,hAll⟩ := odd_t31_h29_nonempty_mobile_two_singleton_anchors
    G hc hShape hn hh ht hF c (by omega) b hLev
  have hBridge' := hBridge
  obtain ⟨hpq,hp,hq,_⟩ := hBridge'
  obtain ⟨dp,_,hSP⟩ := hp
  obtain ⟨dq,_,hSQ⟩ := hq
  have hpM := oddD4State_sub G c dp b (hSP.symm ▸ mem_singleton_self p)
  have hqM := oddD4State_sub G c dq b (hSQ.symm ▸ mem_singleton_self q)
  have hSub : ({p,q} : Finset V) ⊆ oddD4Mobile G c :=
    insert_subset_iff.mpr ⟨hpM,singleton_subset_iff.mpr hqM⟩
  have hDiff : (oddD4Mobile G c\{p,q}).card=1 := by
    rw [card_sdiff_of_subset hSub,hM,card_pair hpq]
  obtain ⟨a,hDa⟩ := card_eq_one.mp hDiff
  have haD : a∈oddD4Mobile G c\{p,q} := hDa.symm ▸ mem_singleton_self _
  obtain ⟨haM,haN⟩ := mem_sdiff.mp haD
  have hap : a≠p := fun he=>haN (he.symm ▸ mem_insert_self p {q})
  have haq : a≠q := fun he=>haN (he.symm ▸ mem_insert_of_mem (mem_singleton_self q))
  have hMS : oddD4Mobile G c={p,q,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨hpM,insert_subset_iff.mpr ⟨hqM,singleton_subset_iff.mpr haM⟩⟩)
    rw [hM,card_insert_of_notMem (by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨hpq,hap.symm⟩),card_pair haq.symm]
  have hAttach := oddD4_outer_mobile_pair_attaches G c b hLev haM hap haq hAll
  have hNonclique := odd_t31_h29_three_mobile_not_clique G hc hShape hn hh ht hF c hM
  have hOriented {t x y : V} (htx : t≠x) (hty : t≠y) (hxy : x≠y)
      (hMS' : oddD4Mobile G c={t,x,y})
      (hBridge' : OddD4SingletonBridge G c b t x)
      (hLeaf : OddD4PairWitness G c b x y)
      (hAll' : ∀ d, (oddD4FlipGraph G).Reachable c d →
        t∈oddD4State G c d b ∨ x∈oddD4State G c d b) :
      G.Adj x t ∧ G.Adj y t ∧ ¬G.Adj x y ∧ Nonempty (OddP3StateProjection G c b t x y) := by
    have hNoLeaf : ¬OddD4PairWitness G c b t y := fun h =>
      hNonclique (oddD4_three_mobile_dual_outer_attachment_clique G hc hShape hn hh ht hF c b
        hBridge' hty.symm hxy.symm hMS' h hLeaf)
    obtain ⟨_,htSingle,hxSingle,hMain⟩ := hBridge'
    obtain ⟨d0,r0,s0⟩ := htSingle
    obtain ⟨d1,r1,s1⟩ := hMain
    obtain ⟨d2,r2,s2⟩ := hxSingle
    obtain ⟨d3,r3,s3⟩ := hLeaf
    have hX := oddD4_pair_witness_of_insertion G c d0 d1 b r0 r1 (v:=x)
      (by rw [s0]; exact fun h=>htx.symm (mem_singleton.mp h)) (by rw [s0,s1,pair_comm])
    have hT := oddD4_pair_witness_of_insertion G c d2 d1 b r2 r1 (v:=t)
      (by rw [s2]; exact fun h=>htx (mem_singleton.mp h)) (by rw [s2,s1])
    have hY := oddD4_pair_witness_of_insertion G c d2 d3 b r2 r3 (v:=y)
      (by rw [s2]; exact fun h=>hxy.symm (mem_singleton.mp h)) (by rw [s2,s3,pair_comm])
    have hCap d := odd_t31_h29_d4ties_card_at_most_two G hc hShape hn hh ht hF d
    have a1 : oddD4Ties G d1.1={t,x} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hT.2,singleton_subset_iff.mpr hX.2⟩)
      ((hCap d1).trans_eq (card_pair htx).symm)).symm
    have a2 : oddD4Ties G d2.1={t,y} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hT.1,singleton_subset_iff.mpr hY.1⟩)
      ((hCap d2).trans_eq (card_pair hty).symm)).symm
    have a3 : oddD4Ties G d3.1={y} :=
      oddD4_leaf_pair_ties_eq G c d2 d3 b r2 r3 s2 s3 hxy.symm hty.symm hLev
        (fun d hd=>(hAll' d hd).elim Or.inr Or.inl)
    have a0 : oddD4Ties G d0.1={x} := by
      ext z
      constructor
      · intro hz
        have hzM := mem_oddD4Mobile.mpr ⟨d0,r0,hz⟩
        rw [hMS'] at hzM
        have hne : z≠t := fun he=>
          Finset.disjoint_left.mp (oddD4State_singleton_ties_outside G c d0 b r0 hLev
            (by rw [s0,card_singleton])) hz (he.symm ▸ s0.symm ▸ mem_singleton_self t)
        rcases ((by simpa only [mem_insert,mem_singleton] using hzM) : z=t∨z=x∨z=y) with rfl|rfl|rfl
        · exact (hne rfl).elim
        · exact mem_singleton_self _
        · let e : OddMaxColoring G :=
            ⟨Function.update d0.1 z (!d0.1 z),odd_tie_profile_flip_max G d0.1 d0.2 z
              (mem_oddD4Ties.mp hz).2⟩
          have hDE : (oddD4FlipGraph G).Adj d0 e := ⟨z,hz,rfl⟩
          have hzB : d0.1 z≠b := fun he=>hne (mem_singleton.mp (s0 ▸
            mem_filter.mpr ⟨mem_oddD4Mobile.mpr ⟨d0,r0,hz⟩,he⟩))
          exact (hNoLeaf ⟨e,r0.trans hDE.reachable,
            by rw [oddD4State_flip G c d0 e b r0 hz rfl,if_neg hzB,s0,pair_comm]⟩).elim
      · intro hz
        rw [mem_singleton.mp hz]
        exact hX.1
    have hxT : G.Adj x t := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF d1 hX.2 hT.2 htx.symm
    have hyT : G.Adj y t := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF d2 hY.1 hT.1 hty.symm
    have hxy' : ¬G.Adj x y := by
      intro he
      apply hNonclique
      rw [hMS']
      intro a ha z hz hne
      have ha' : a=t∨a=x∨a=y := by simpa only [mem_coe,mem_insert,mem_singleton] using ha
      have hz' : z=t∨z=x∨z=y := by simpa only [mem_coe,mem_insert,mem_singleton] using hz
      rcases ha' with rfl|rfl|rfl <;> rcases hz' with rfl|rfl|rfl <;> first
        | exact (hne rfl).elim | exact hxT | exact hxT.symm | exact hyT | exact hyT.symm
        | exact he | exact he.symm
    exact ⟨hxT,hyT,hxy',⟨⟨d0,d1,d2,d3,r0,r1,r2,r3,s0,s1,s2,s3,a0,a1,a2,a3⟩⟩⟩
  rcases hAttach with hA|hB
  · have hMS' : oddD4Mobile G c={q,p,a} := hMS.trans (insert_comm _ _ _)
    obtain ⟨hx,hy,hxy,hFrame⟩ :=
      hOriented hpq.symm haq.symm hap.symm hMS' (oddD4_bridge_symm G c b hBridge) hA
        (fun d hd=>(hAll d hd).elim Or.inr Or.inl)
    exact ⟨b,q,p,a,hpq.symm,haq.symm,hap.symm,hx,hy,hxy,hMS',hFrame⟩
  · obtain ⟨hx,hy,hxy,hFrame⟩ := hOriented hpq hap.symm haq.symm hMS hBridge hB hAll
    exact ⟨b,p,q,a,hpq,hap.symm,haq.symm,hx,hy,hxy,hMS,hFrame⟩

#print axioms odd_t31_h29_three_mobile_exact_path_frame
end Wowii384b.Kernel
