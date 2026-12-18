/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The level-1 labels form a unique bridged pair in a nonempty actual
component; every state contains at least one of the two anchor labels. -/
theorem odd_t31_h29_nonempty_mobile_two_singleton_anchors
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G) (c : OddMaxColoring G)
    (hM : 0 < (oddD4Mobile G c).card) (b : Bool)
    (hLev : ∀ x, (oddD4FlipGraph G).Reachable c x →
      (oddD4State G c x b).card=1 ∨ (oddD4State G c x b).card=2) :
    ∃ u v : V, OddD4SingletonBridge G c b u v ∧
      ∀ e, (oddD4FlipGraph G).Reachable c e →
        u∈oddD4State G c e b ∨ v∈oddD4State G c e b := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp hM
  obtain ⟨d,hDR,hwd⟩ := mem_oddD4Mobile.mp hw
  let e : OddMaxColoring G :=
    ⟨Function.update d.1 w (!d.1 w),odd_tie_profile_flip_max G d.1 d.2 w
      (mem_oddD4Ties.mp hwd).2⟩
  have hDE : (oddD4FlipGraph G).Adj d e := ⟨w,hwd,rfl⟩
  have hER := hDR.trans hDE.reachable
  obtain ⟨u,huS⟩ : ∃ u, OddD4SingletonWitness G c b u := by
    obtain ⟨u,v,_,⟨hs,_⟩|⟨hs,_⟩⟩ :=
      oddD4_adjacent_singleton_pair_shapes G c d e b hDR hDE hLev
    · exact ⟨u,d,hDR,hs⟩
    · exact ⟨u,e,hER,hs⟩
  obtain ⟨v,hBridge⟩ : ∃ v, OddD4SingletonBridge G c b u v := by
    by_contra! hNo
    have huS' := huS
    obtain ⟨f,hFR,hFS⟩ := huS'
    have huM := oddD4State_sub G c f b (hFS.symm ▸ mem_singleton_self _)
    have hAll := oddD4_bridge_closed_anchors_hit_every_state G c b hLev {u}
      (mem_singleton_self _) huS
      (fun x hx=>(mem_singleton.mp hx).symm ▸ huS)
      (fun x hx y h=> (hNo y (mem_singleton.mp hx ▸ h)).elim)
    obtain ⟨g,hGR,huG⟩ := mem_oddD4Mobile.mp huM
    let g' : OddMaxColoring G :=
      ⟨Function.update g.1 u (!g.1 u),odd_tie_profile_flip_max G g.1 g.2 u
        (mem_oddD4Ties.mp huG).2⟩
    have hGG' : (oddD4FlipGraph G).Adj g g' := ⟨u,huG,rfl⟩
    obtain ⟨z,hz,hzS⟩ := hAll g hGR
    have huS₁ : u∈oddD4State G c g b := mem_singleton.mp hz ▸ hzS
    obtain ⟨z',hz',hzS'⟩ := hAll g' (hGR.trans hGG'.reachable)
    have huS₂ : u∈oddD4State G c g' b := mem_singleton.mp hz' ▸ hzS'
    rw [oddD4State_flip G c g g' b hGR huG rfl, if_pos (mem_filter.mp huS₁).2] at huS₂
    exact (mem_erase.mp huS₂).1 rfl
  have hvs := hBridge.2.2.1
  have hRsing (x : V) (hx : x∈({u,v}:Finset V)) : OddD4SingletonWitness G c b x := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with rfl|rfl
    · exact huS
    · exact hvs
  have hRclosed (x : V) (hx : x∈({u,v}:Finset V)) (y : V)
      (hy : OddD4SingletonBridge G c b x y) : y∈({u,v}:Finset V) := by
    rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with hx'|hx'
    · subst x
      have he := oddD4_no_two_distinct_bridge_neighbors G hc hShape hn hh ht hF c b hy hBridge
      exact he.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    · subst x
      have he := oddD4_no_two_distinct_bridge_neighbors G hc hShape hn hh ht hF c b hy
        (oddD4_bridge_symm G c b hBridge)
      exact he.symm ▸ mem_insert_self u {v}
  refine ⟨u,v,hBridge,fun e hER=>?_⟩
  obtain ⟨x,hx,hxS⟩ := oddD4_bridge_closed_anchors_hit_every_state G c b hLev {u,v}
    (mem_insert_self _ _) huS hRsing hRclosed e hER
  rcases ((by simpa only [mem_insert,mem_singleton] using hx) : x=u∨x=v) with rfl|rfl
  · exact Or.inl hxS
  · exact Or.inr hxS


private theorem oddD4_three_mobile_dual_outer_attachment_clique
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (b : Bool) {u v a : V}
    (hBridge : OddD4SingletonBridge G c b u v)
    (hau : a≠u) (hav : a≠v)
    (hM : oddD4Mobile G c={u,v,a})
    (hA : OddD4PairWitness G c b u a) (hB : OddD4PairWitness G c b v a) :
    G.IsClique ((oddD4Mobile G c) : Set V) := by
  obtain ⟨huv,hu,hv,hC⟩ := hBridge
  obtain ⟨du,hRU,hSU⟩ := hu
  obtain ⟨dv,hRV,hSV⟩ := hv
  obtain ⟨ec,hRC,hSC⟩ := hC
  obtain ⟨eu,hRUA,hSUA⟩ := hA
  obtain ⟨ev,hRVA,hSVA⟩ := hB
  have hCU := oddD4_pair_witness_of_insertion G c dv ec b hRV hRC
    (v:=u) (by rw [hSV]; exact (fun h=>huv (mem_singleton.mp h))) (by rw [hSV,hSC])
  have hCV := oddD4_pair_witness_of_insertion G c du ec b hRU hRC
    (v:=v) (by rw [hSU]; exact (fun h=>huv.symm (mem_singleton.mp h)))
    (by rw [hSU,hSC,pair_comm])
  have huA := (oddD4_pair_witness_of_insertion G c du eu b hRU hRUA
    (v:=a) (by rw [hSU]; exact (fun h=>hau (mem_singleton.mp h)))
    (by rw [hSU,hSUA,pair_comm])).1
  have hvA := (oddD4_pair_witness_of_insertion G c dv ev b hRV hRVA
    (v:=a) (by rw [hSV]; exact (fun h=>hav (mem_singleton.mp h)))
    (by rw [hSV,hSVA,pair_comm])).1
  have hCli f := odd_t31_h29_d4tie_clique G hc hShape hn hh ht hF f
  have hadjUV := hCli ec hCU.2 hCV.2 huv
  have hadjUA := hCli dv hCU.1 hvA hau.symm
  have hadjVA := hCli du hCV.1 huA hav.symm
  rw [hM]
  intro x hx y hy hxy
  have hx' : x=u ∨ x=v ∨ x=a := by simpa only [mem_coe,mem_insert,mem_singleton] using hx
  have hy' : y=u ∨ y=v ∨ y=a := by simpa only [mem_coe,mem_insert,mem_singleton] using hy
  rcases hx' with rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl <;> first
    | exact (hxy rfl).elim
    | exact hadjUV
    | exact hadjUV.symm
    | exact hadjUA
    | exact hadjUA.symm
    | exact hadjVA
    | exact hadjVA.symm

private theorem oddD4_three_mobile_states_in_four_set
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (b : Bool) (hM : (oddD4Mobile G c).card=3) :
    ∃ S : Finset (Finset V), S.card≤4 ∧ ∀ d, (oddD4FlipGraph G).Reachable c d →
      oddD4State G c d b∈S := by
  classical
  have hLev := odd_t31_h29_three_mobile_inner_levels G hc hShape hn hh ht hF c hM b
  obtain ⟨u,v,hBridge,hAll⟩ := odd_t31_h29_nonempty_mobile_two_singleton_anchors
    G hc hShape hn hh ht hF c (by omega) b hLev
  have hBridge' := hBridge
  obtain ⟨huv,hu,hv,_⟩ := hBridge'
  obtain ⟨du,_,hSU⟩ := hu
  obtain ⟨dv,_,hSV⟩ := hv
  have huM := oddD4State_sub G c du b (hSU.symm ▸ mem_singleton_self u)
  have hvM := oddD4State_sub G c dv b (hSV.symm ▸ mem_singleton_self v)
  have hSub : ({u,v} : Finset V) ⊆ oddD4Mobile G c :=
    insert_subset_iff.mpr ⟨huM,singleton_subset_iff.mpr hvM⟩
  have hDiff : (oddD4Mobile G c\{u,v}).card=1 := by
    rw [card_sdiff_of_subset hSub,hM,card_pair huv]
  obtain ⟨a,hDa⟩ := card_eq_one.mp hDiff
  have haD : a∈oddD4Mobile G c\{u,v} := hDa.symm ▸ mem_singleton_self _
  obtain ⟨haM,haN⟩ := mem_sdiff.mp haD
  have hau : a≠u := fun he=>haN (he.symm ▸ mem_insert_self u {v})
  have hav : a≠v := fun he=>haN (he.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  have hMS : oddD4Mobile G c={u,v,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨huM,insert_subset_iff.mpr ⟨hvM,singleton_subset_iff.mpr haM⟩⟩)
    rw [hM,card_insert_of_notMem (by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨huv,hau.symm⟩),card_pair hav.symm]
  have hOneAttach := oddD4_outer_mobile_pair_attaches G c b hLev haM hau hav hAll
  have hNotBoth (hA : OddD4PairWitness G c b u a) (hB : OddD4PairWitness G c b v a) : False :=
    odd_t31_h29_three_mobile_not_clique G hc hShape hn hh ht hF c hM
      (oddD4_three_mobile_dual_outer_attachment_clique G hc hShape hn hh ht hF c b
        hBridge hau hav hMS hA hB)
  have hGeneric (p q : V) (hpq : p≠q) (hap : a≠p) (haq : a≠q)
      (hM' : oddD4Mobile G c={p,q,a})
      (hHit : ∀ d, (oddD4FlipGraph G).Reachable c d →
        p∈oddD4State G c d b ∨ q∈oddD4State G c d b)
      (hNotQ : ¬OddD4PairWitness G c b q a) :
      ∃ S : Finset (Finset V), S.card≤4 ∧ ∀ d, (oddD4FlipGraph G).Reachable c d →
        oddD4State G c d b∈S := by
    let S : Finset (Finset V) := {{p},{q},{p,q},{p,a}}
    refine ⟨S,?_,?_⟩
    · calc
        S.card ≤ ({{q},{p,q},{p,a}} : Finset (Finset V)).card+1 := card_insert_le _ _
        _ ≤ (({{p,q},{p,a}} : Finset (Finset V)).card+1)+1 :=
          Nat.add_le_add_right (card_insert_le _ _) _
        _ ≤ 4 := by
          have he : ({{p,a}} : Finset (Finset V)).card=1 := card_singleton _
          have hh' := card_insert_le ({p,q} : Finset V) ({{p,a}} : Finset (Finset V))
          omega
    intro d hDR
    rcases hLev d hDR with h1|h2
    · obtain ⟨x,hX⟩ := card_eq_one.mp h1
      rcases hHit d hDR with hP|hQ
      · have hxp : p=x := mem_singleton.mp (hX ▸ hP)
        exact mem_insert.mpr (Or.inl (hX.trans (congrArg (fun z : V=>({z}:Finset V)) hxp.symm)))
      · have hxq : q=x := mem_singleton.mp (hX ▸ hQ)
        exact mem_insert.mpr (Or.inr (mem_insert.mpr
          (Or.inl (hX.trans (congrArg (fun z : V=>({z}:Finset V)) hxq.symm)))))
    · obtain ⟨x,y,hxy,hXY⟩ := card_eq_two.mp h2
      have hxM : x∈oddD4Mobile G c := oddD4State_sub G c d b (hXY.symm ▸ mem_insert_self _ _)
      have hyM : y∈oddD4Mobile G c := oddD4State_sub G c d b
        (hXY.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      have hx : x=p∨x=q∨x=a := by
        rw [hM'] at hxM
        simpa only [mem_insert,mem_singleton] using hxM
      have hy : y=p∨y=q∨y=a := by
        rw [hM'] at hyM
        simpa only [mem_insert,mem_singleton] using hyM
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      · exact (hxy rfl).elim
      · rw [hXY]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · rw [hXY]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · rw [hXY,pair_comm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · exact (hxy rfl).elim
      · exact (hNotQ ⟨d,hDR,hXY⟩).elim
      · rw [hXY,pair_comm]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · exact (hNotQ ⟨d,hDR,hXY.trans (pair_comm _ _)⟩).elim
      · exact (hxy rfl).elim
  rcases hOneAttach with hA|hB
  · exact hGeneric u v huv hau hav hMS hAll (fun hB=>hNotBoth hA hB)
  · have he : ({u,v,a} : Finset V) = {v,u,a} := insert_comm _ _ _
    exact hGeneric v u huv.symm hav hau (hMS.trans he)
      (fun d hd=>(hAll d hd).elim Or.inr Or.inl) (fun hA=>hNotBoth hA hB)

/-- No actual canonical (33,31,29) component has five distinct reachable
maximum colorings under degree-four tie flips. Thus every simple flip
path has at most three edges, not merely at most three pivot sites. -/
theorem odd_t31_h29_d4_no_five_reachable_cuts
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (d : Fin 5 ↪ OddMaxColoring G)
    (hDR : ∀ i, (oddD4FlipGraph G).Reachable c (d i)) : False := by
  classical
  have h3 := odd_t31_h29_d4_mobile_card_le_three G hc hShape hn hh ht hF c
  let b := true
  have hS : ∃ S : Finset (Finset V), S.card≤4 ∧ ∀ e, (oddD4FlipGraph G).Reachable c e →
      oddD4State G c e b∈S := by
    by_cases h2 : (oddD4Mobile G c).card≤2
    · refine ⟨(oddD4Mobile G c).powerset,?_,fun e _=>mem_powerset.mpr (oddD4State_sub G c e b)⟩
      rw [card_powerset]
      exact (Nat.pow_le_pow_right (by decide) h2).trans_eq (by decide)
    · exact oddD4_three_mobile_states_in_four_set G hc hShape hn hh ht hF c b (by omega)
  obtain ⟨S,hSc,hSm⟩ := hS
  let image := (Finset.univ : Finset (Fin 5)).image (fun i=>oddD4State G c (d i) b)
  have hi : Function.Injective (fun i=>oddD4State G c (d i) b) :=
    fun {i j} h=>d.injective (oddD4State_inj G c (d i) (d j) b (hDR i) (hDR j) h)
  have hIc : image.card=5 := by
    change (Finset.univ.image (fun i=>oddD4State G c (d i) b)).card=5
    rw [card_image_of_injective _ hi]
    decide
  have hIS : image⊆S := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact hSm (d i) (hDR i)
  have h := card_le_card hIS
  omega

#print axioms odd_t31_h29_d4_no_five_reachable_cuts
end Wowii384b.Kernel
