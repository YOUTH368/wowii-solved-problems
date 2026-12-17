import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.Finite

open Finset
namespace Wowii325
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def shell : Set V := {x | G.degree x = 2 ∨ ∃ y, G.degree y = 2 ∧ G.Adj x y}
abbrev shellGraph := G.induce (shell G)
abbrev Component := (shellGraph G).ConnectedComponent
abbrev cls (x : shell G) : Component G := (shellGraph G).connectedComponentMk x

theorem degreeIn (x : V) (hx : G.degree x = 2) : x ∈ shell G := Or.inl hx
theorem adjacentIn (x y : V) (hy : G.degree y = 2) (h : G.Adj x y) : x ∈ shell G :=
  Or.inr ⟨y, hy, h⟩

theorem cls_eq {x y : shell G} (h : G.Adj x.val y.val) : cls G x = cls G y :=
  SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (G := shellGraph G) h

theorem exists_rep (c : Component G) :
    ∃ x : shell G, G.degree x.val = 2 ∧ cls G x = c := by
  refine SimpleGraph.ConnectedComponent.ind (G := shellGraph G) ?_ c
  intro x
  rcases x.property with hx | ⟨y,hy,hxy⟩
  · exact ⟨x,hx,rfl⟩
  · exact ⟨⟨y,degreeIn G y hy⟩,hy,(cls_eq G hxy).symm⟩

def rep (c : Component G) : shell G := Classical.choose (exists_rep G c)
theorem rep_deg (c : Component G) : G.degree (rep G c).val = 2 :=
  (Classical.choose_spec (exists_rep G c)).1
theorem cls_rep (c : Component G) : cls G (rep G c) = c :=
  (Classical.choose_spec (exists_rep G c)).2
theorem rep_injective : Function.Injective (fun c => (rep G c).val) := by
  intro x y h
  have hh : rep G x = rep G y := Subtype.ext h
  simpa only [cls_rep] using congrArg (cls G) hh

theorem card_le_of_rep (B : Finset V) (hb : ∀ c, (rep G c).val ∈ B) :
    Nat.card (Component G) ≤ B.card := by
  let f : Component G → B := fun c => ⟨(rep G c).val, hb c⟩
  have hi : Function.Injective f := by
    intro x y h
    apply rep_injective G
    exact congrArg (fun z : B => z.val) h
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe] at hh
  exact hh

theorem twoNeighbors (x : V) (hd : G.degree x = 2) :
    ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  have hcard : (G.neighborFinset x).card = 2 :=
    (G.card_neighborFinset_eq_degree x).trans hd
  obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a,b,hab,?_,?_⟩
  · exact (G.mem_neighborFinset x a).1 (by simp [h])
  · exact (G.mem_neighborFinset x b).1 (by simp [h])

def common (u v z : V) : Prop := G.Adj u z ∧ G.Adj v z

def bad (u v : V) : Finset V := by
  classical
  exact univ.filter fun z => z ≠ u ∧ z ≠ v ∧ ¬ common G u v z

theorem mem_bad (u v z : V) :
    z ∈ bad G u v ↔ z ≠ u ∧ z ≠ v ∧ ¬ common G u v z := by
  classical
  simp [bad]

theorem card_bound_without_common (u v : V) (huv : u ≠ v)
    (hn : ∀ x, ¬ common G u v x) :
    Nat.card (Component G) ≤ (bad G u v).card := by
  classical
  by_cases h : Nonempty (Component G)
  · obtain ⟨c⟩ := h
    let x := rep G c
    obtain ⟨a,b,hab,ha,hb⟩ := twoNeighbors G x.val (rep_deg G c)
    let a' : shell G := ⟨a, adjacentIn G a x.val (rep_deg G c) ha.symm⟩
    let b' : shell G := ⟨b, adjacentIn G b x.val (rep_deg G c) hb.symm⟩
    have hca : cls G a' = c := (cls_eq G ha).symm.trans (cls_rep G c)
    have hcb : cls G b' = c := (cls_eq G hb).symm.trans (cls_rep G c)
    have hra (d : Component G) : (rep G d).val ≠ a := by
      intro he
      have hr : rep G d = a' := Subtype.ext he
      have hdc : d = c := (cls_rep G d).symm.trans ((congrArg (cls G) hr).trans hca)
      subst d
      exact G.loopless.irrefl a (he ▸ ha)
    have hrb (d : Component G) : (rep G d).val ≠ b := by
      intro he
      have hr : rep G d = b' := Subtype.ext he
      have hdc : d = c := (cls_rep G d).symm.trans ((congrArg (cls G) hr).trans hcb)
      subst d
      exact G.loopless.irrefl b (he ▸ hb)
    have h₁ := card_le_of_rep G (univ \ {a,b})
      (fun d => mem_sdiff.mpr ⟨mem_univ _, by simp [hra,hrb]⟩)
    have hww : bad G u v = univ \ {u,v} := by
      ext z
      simp [mem_bad,hn]
    rw [card_sdiff_of_subset (subset_univ _)] at h₁
    rw [hww,card_sdiff_of_subset (subset_univ _)]
    simpa [hab,huv] using h₁
  · let : IsEmpty (Component G) := ⟨fun c => h ⟨c⟩⟩
    simp

theorem main_component (u v : V) (hex : ∃ x, common G u v x)
    (hd : ∃ y, G.degree y = 2 ∧ (y = u ∨ y = v ∨ common G u v y)) :
    ∃ main : Component G, ∀ z : shell G,
      (z.val = u ∨ z.val = v ∨ common G u v z.val) → cls G z = main := by
  obtain ⟨x,hux,hvx⟩ := hex
  obtain ⟨y,hy,hyu|hyv|⟨huy,hvy⟩⟩ := hd
  · subst y
    let u' : shell G := ⟨u, degreeIn G u hy⟩
    let x' : shell G := ⟨x, adjacentIn G x u hy hux.symm⟩
    refine ⟨cls G u', ?_⟩
    intro z hz
    rcases hz with hz | hz | ⟨huz,_⟩
    · exact congrArg (cls G) (Subtype.ext hz)
    · exact (cls_eq G (x := z) (y := x') (hz.symm ▸ hvx)).trans (cls_eq G (x := x') (y := u') hux.symm)
    · exact cls_eq G huz.symm
  · subst y
    let v' : shell G := ⟨v, degreeIn G v hy⟩
    let x' : shell G := ⟨x, adjacentIn G x v hy hvx.symm⟩
    refine ⟨cls G v', ?_⟩
    intro z hz
    rcases hz with hz | hz | ⟨_,hvz⟩
    · exact (cls_eq G (x := z) (y := x') (hz.symm ▸ hux)).trans (cls_eq G (x := x') (y := v') hvx.symm)
    · exact congrArg (cls G) (Subtype.ext hz)
    · exact cls_eq G hvz.symm
  · let y' : shell G := ⟨y, degreeIn G y hy⟩
    let u' : shell G := ⟨u, adjacentIn G u y hy huy⟩
    let v' : shell G := ⟨v, adjacentIn G v y hy hvy⟩
    refine ⟨cls G y', ?_⟩
    intro z hz
    rcases hz with hz | hz | ⟨huz,_⟩
    · exact cls_eq G (hz.symm ▸ huy)
    · exact cls_eq G (hz.symm ▸ hvy)
    · exact (cls_eq G (x := z) (y := u') huz.symm).trans (cls_eq G (x := u') (y := y') huy)

theorem structure_from_threshold (u v : V) (huv : u ≠ v)
    (hthreshold : (bad G u v).card + 1 ≤ Nat.card (Component G)) :
    bad G u v = ∅ ∧ ∃ x, G.degree x = 2 := by
  classical
  let W := bad G u v
  change W.card + 1 ≤ Nat.card (Component G) at hthreshold
  have hn : ∃ x, common G u v x := by
    by_contra h
    have hh := card_bound_without_common G u v huv (not_exists.mp h)
    change Nat.card (Component G) ≤ W.card at hh
    omega
  have hs : ∃ y, G.degree y = 2 ∧ (y = u ∨ y = v ∨ common G u v y) := by
    by_contra h
    have hb (c : Component G) : (rep G c).val ∈ W :=
      (mem_bad G _ _ _).2
        ⟨fun he => h ⟨_,rep_deg G c, Or.inl he⟩,
         fun he => h ⟨_,rep_deg G c, Or.inr (Or.inl he)⟩,
         fun he => h ⟨_,rep_deg G c, Or.inr (Or.inr he)⟩⟩
    have hh := card_le_of_rep G W hb
    omega
  obtain ⟨main,hmain⟩ := main_component G u v hn hs
  have hW (z : shell G) (hz : cls G z ≠ main) : z.val ∈ W := by
    exact (mem_bad G _ _ _).2
      ⟨fun he => hz (hmain z (Or.inl he)),
       fun he => hz (hmain z (Or.inr (Or.inl he))),
       fun he => hz (hmain z (Or.inr (Or.inr he)))⟩
  suffices hAll : ∀ c : Component G, c = main by
    let : Unique (Component G) := ⟨⟨main⟩,hAll⟩
    have hc : Nat.card (Component G) = 1 := Nat.card_unique
    have hc' : W.card = 0 := by omega
    exact ⟨card_eq_zero.mp hc', by obtain ⟨y,hy,_⟩ := hs; exact ⟨y,hy⟩⟩
  intro c
  by_contra hc
  have hrn : cls G (rep G c) ≠ main := by simpa only [cls_rep] using hc
  obtain ⟨a,_,_,ha,_⟩ := twoNeighbors G (rep G c).val (rep_deg G c)
  let a' : shell G := ⟨a, adjacentIn G a _ (rep_deg G c) ha.symm⟩
  have hca : cls G a' = c := (cls_eq G ha).symm.trans (cls_rep G c)
  have hWa : a ∈ W := hW a' (by rwa [hca])
  have hre (d : Component G) : (rep G d).val ≠ a := by
    intro hv
    have hdc : d = c := (cls_rep G d).symm.trans
      ((congrArg (cls G) (Subtype.ext hv)).trans hca)
    subst d
    exact G.loopless.irrefl a (hv ▸ ha)
  let f : Component G → W := fun d =>
    if hd : d = main then ⟨a,hWa⟩
    else ⟨(rep G d).val, hW _ (by simpa only [cls_rep] using hd)⟩
  have hf : Function.Injective f := by
    intro d e he
    have he' := congrArg Subtype.val he
    by_cases hd : d = main <;> by_cases hde : e = main
    · exact hd.trans hde.symm
    · simp [f,hd,hde,(hre e).symm] at he'
    · simp [f,hd,hde,hre d] at he'
    · exact rep_injective G (by simpa [f,hd,hde] using he')
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥W), Fintype.card_coe] at hh
  omega

theorem common_of_bad_empty (u v x : V) (he : bad G u v = ∅)
    (hxu : x ≠ u) (hxv : x ≠ v) : common G u v x := by
  classical
  by_contra h
  have := (mem_bad G u v x).2 ⟨hxu,hxv,h⟩
  simp [he] at this

def Total (D : Finset V) : Prop := ∀ x, ∃ y ∈ D, G.Adj x y

def WellTotal : Prop :=
  ∀ D : Finset V, Total G D →
    (∀ E ⊆ D, Total G E → E = D) →
    ∀ E : Finset V, Total G E → D.card ≤ E.card

theorem total_card_ge_two (D : Finset V) (hd : Total G D) (x : V) : 2 ≤ D.card := by
  obtain ⟨a,ha,_⟩ := hd x
  obtain ⟨b,hb,hab⟩ := hd a
  have hn : a ≠ b := fun e => G.loopless.irrefl a (e.symm ▸ hab)
  have hs : {a,b} ⊆ D := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · rwa [mem_singleton.mp hz]
  simpa [hn] using card_le_card hs

theorem total_pair (u v x q : V) (he : bad G u v = ∅) (hx : common G u v x)
    (hq : q = u ∨ q = v) : Total G {q,x} := by
  intro z
  by_cases hzu : z = u
  · subst z
    exact ⟨x,by simp,hx.1⟩
  by_cases hzv : z = v
  · subst z
    exact ⟨x,by simp,hx.2⟩
  have hz := common_of_bad_empty G u v z he hzu hzv
  rcases hq with hq | hq
  · subst q
    exact ⟨u,by simp,hz.1.symm⟩
  · subst q
    exact ⟨v,by simp,hz.2.symm⟩

theorem has_total_pair (u v : V) (huv : u ≠ v) (hn : ¬G.Adj u v)
    (he : bad G u v = ∅) (hdegree : ∃ y, G.degree y = 2)
    (D : Finset V) (hd : Total G D) :
    ∃ E ⊆ D, E.card = 2 ∧ Total G E := by
  classical
  by_cases hu : u ∈ D
  · obtain ⟨x,hx,hux⟩ := hd u
    have hx₁ : x ≠ u := fun h => G.loopless.irrefl u (h ▸ hux)
    have hx₂ : x ≠ v := fun h => hn (h ▸ hux)
    exact ⟨{u,x},by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hu
      · rwa [mem_singleton.mp hz], by simp [hx₁.symm],
      total_pair G u v x u he (common_of_bad_empty G _ _ _ he hx₁ hx₂) (Or.inl rfl)⟩
  by_cases hv : v ∈ D
  · obtain ⟨x,hx,hvx⟩ := hd v
    have hx₁ : x ≠ u := fun h => hn (h ▸ hvx.symm)
    have hx₂ : x ≠ v := fun h => G.loopless.irrefl v (h ▸ hvx)
    exact ⟨{v,x},by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hv
      · rwa [mem_singleton.mp hz], by simp [hx₂.symm],
      total_pair G u v x v he (common_of_bad_empty G _ _ _ he hx₁ hx₂) (Or.inr rfl)⟩
  obtain ⟨y,hy⟩ := hdegree
  have hc (z : V) (hz : z ∈ D) : common G u v z :=
    common_of_bad_empty G _ _ _ he (fun h => hu (h ▸ hz)) (fun h => hv (h ▸ hz))
  have hyhub : y = u ∨ y = v := by
    by_contra h
    have hc' := common_of_bad_empty G _ _ _ he
      (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
    have hs : {u,v} ⊆ G.neighborFinset y := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (G.mem_neighborFinset y _).2 hc'.1.symm
      · exact (G.mem_neighborFinset y z).2 ((mem_singleton.mp hz).symm ▸ hc'.2.symm)
    have hs' : G.neighborFinset y = {u,v} :=
      (Finset.eq_of_subset_of_card_le hs (by
        rw [G.card_neighborFinset_eq_degree,hy]
        simp [huv])).symm
    obtain ⟨z,hz,hyz⟩ := hd y
    have hp : z ∈ ({u,v} : Finset V) := hs' ▸ (G.mem_neighborFinset y z).2 hyz
    rcases mem_insert.mp hp with hzu|hzv
    · exact hu (hzu ▸ hz)
    · exact hv ((mem_singleton.mp hzv) ▸ hz)
  have hsub : D ⊆ G.neighborFinset y := by
    intro z hz
    rw [G.mem_neighborFinset]
    rcases hyhub with hyu|hyv
    · exact hyu.symm ▸ (hc z hz).1
    · exact hyv.symm ▸ (hc z hz).2
  have hle := card_le_card hsub
  rw [G.card_neighborFinset_eq_degree,hy] at hle
  exact ⟨D,Subset.rfl,le_antisymm hle (total_card_ge_two G D hd u),hd⟩

def edgeNeighborhoodComplement (u v : V) : Finset V := by
  classical
  exact univ.filter fun z => Gᶜ.Adj u z ∨ Gᶜ.Adj v z

theorem edgeNeighborhoodComplement_eq (u v : V) (huv : u ≠ v) (hn : ¬G.Adj u v) :
    edgeNeighborhoodComplement G u v = insert u (insert v (bad G u v)) := by
  classical
  ext z
  by_cases hu : z = u
  · subst z
    simp [edgeNeighborhoodComplement, SimpleGraph.compl_adj,huv.symm,
      show ¬G.Adj v u from fun h => hn h.symm]
  by_cases hv : z = v
  · subst z
    simp [edgeNeighborhoodComplement,SimpleGraph.compl_adj,huv,hn]
  have hu' : ¬u = z := fun he => hu he.symm
  have hv' : ¬v = z := fun he => hv he.symm
  simp [edgeNeighborhoodComplement,SimpleGraph.compl_adj,mem_bad,hu,hv,hu',hv',common]
  tauto

theorem edgeNeighborhoodComplement_card (u v : V) (huv : u ≠ v) (hn : ¬G.Adj u v) :
    (edgeNeighborhoodComplement G u v).card = (bad G u v).card + 2 := by
  rw [edgeNeighborhoodComplement_eq G u v huv hn]
  rw [card_insert_of_notMem,card_insert_of_notMem]
  · exact fun h => ((mem_bad G _ _ _).1 h).2.1 rfl
  · simp [mem_bad,huv]

/-- A witnessing complement edge satisfying the catalogue's minimum-neighborhood bound
implies well-total domination, in fact with minimum size two. -/
theorem conjecture325 (u v : V) (huv : u ≠ v) (hn : ¬G.Adj u v)
    (hthreshold : (edgeNeighborhoodComplement G u v).card ≤
      1 + Nat.card (Component G)) : WellTotal G := by
  rw [edgeNeighborhoodComplement_card G u v huv hn] at hthreshold
  have ht : (bad G u v).card + 1 ≤ Nat.card (Component G) := by omega
  obtain ⟨he,hd⟩ := structure_from_threshold G u v huv ht
  intro D hD hmin E hE
  obtain ⟨P,hP,hcard,hPT⟩ := has_total_pair G u v huv hn he hd D hD
  rw [← hmin P hP hPT,hcard]
  exact total_card_ge_two G E hE u

/-- The finite set of all complement-edge neighborhood sizes.
Both orientations of an edge give the same value. -/
def edgeBoundValues : Finset ℕ := by
  classical
  exact (((univ : Finset V).product univ).filter fun e => Gᶜ.Adj e.1 e.2).image
    (fun e => (edgeNeighborhoodComplement G e.1 e.2).card)

/-- The literal finite-minimum version, when the complement has an edge. -/
theorem conjecture325_catalogue (h : (edgeBoundValues G).Nonempty)
    (hbound : (edgeBoundValues G).min' h ≤ 1 + Nat.card (Component G)) :
    WellTotal G := by
  classical
  have hm := Finset.min'_mem (edgeBoundValues G) h
  unfold edgeBoundValues at hm
  obtain ⟨e,he,heq⟩ := mem_image.mp hm
  have hne : e.1 ≠ e.2 ∧ ¬G.Adj e.1 e.2 :=
    (G.compl_adj e.1 e.2).1 (mem_filter.mp he).2
  exact conjecture325 G e.1 e.2 hne.1 hne.2 (heq.symm ▸ hbound)

/-- If the complement has no edges, the finite minimum is not defined;
nevertheless the conclusion holds separately for these complete graphs. -/
theorem complete_wellTotal (x : V) (hc : ∀ a b : V, a ≠ b → G.Adj a b) :
    WellTotal G := by
  classical
  intro D hD hmin E hE
  obtain ⟨a,ha,_⟩ := hD x
  obtain ⟨b,hb,hab⟩ := hD a
  have hn : a ≠ b := fun e => G.loopless.irrefl a (e.symm ▸ hab)
  have hs : {a,b} ⊆ D := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · rwa [mem_singleton.mp hz]
  have hpair : Total G {a,b} := by
    intro z
    by_cases hza : z = a
    · exact ⟨b,by simp,hza.symm ▸ hab⟩
    · exact ⟨a,by simp,hc z a hza⟩
  rw [← hmin _ hs hpair,card_pair hn]
  exact total_card_ge_two G E hE x

#print axioms conjecture325_catalogue
#print axioms complete_wellTotal
end
end Wowii325

namespace Wowii325.OpenReading
open Finset
def openShell {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set V := {x | ∃ y, G.degree y = 2 ∧ G.Adj x y}
noncomputable def openComponentCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := Nat.card (G.induce (openShell G)).ConnectedComponent

private def listed (u v : Fin 7) : Prop :=
    (u, v) ∈ ({(0, 2), (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3)} :
      Finset (Fin 7 × Fin 7))
private instance (u v : Fin 7) : Decidable (listed u v) := by
  unfold listed
  infer_instance
def witness : SimpleGraph (Fin 7) where
  Adj u v := listed u v ∨ listed v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by
    constructor
    change ∀ u : Fin 7, ¬ (listed u u ∨ listed u u)
    decide
instance : DecidableRel witness.Adj := fun u v =>
  inferInstanceAs (Decidable (listed u v ∨ listed v u))

theorem witness_connected : witness.Connected := by
  have hc : ∀ v : Fin 7, v = 0 ∨ witness.Adj 0 v ∨
      ∃ w, witness.Adj 0 w ∧ witness.Adj w v := by decide
  have reach : ∀ v : Fin 7, witness.Reachable 0 v := by
    intro v
    rcases hc v with rfl | h | ⟨w, h0, hv⟩
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact h0.reachable.trans hv.reachable
  exact { preconnected := fun a b => (reach a).symm.trans (reach b), nonempty := ⟨0⟩ }

def degreeTwoSet : Finset (Fin 7) := {2, 4, 5, 6}
def openVertices : Finset (Fin 7) := {0, 1, 3}
theorem degreeTwoSet_correct (v : Fin 7) : witness.degree v = 2 ↔ v ∈ degreeTwoSet := by
  have h : ∀ v : Fin 7, witness.degree v = 2 ↔ v ∈ degreeTwoSet := by decide
  exact h v
theorem openShell_eq : openShell witness = (openVertices : Set (Fin 7)) := by
  have h : ∀ v : Fin 7, (∃ u, witness.degree u = 2 ∧ witness.Adj v u) ↔
      v ∈ openVertices := by decide
  exact Set.ext h
theorem openShell_edgeless : witness.induce (openShell witness) = ⊥ := by
  rw [openShell_eq]
  have hn : ∀ u v : Fin 7, u ∈ openVertices → v ∈ openVertices → ¬ witness.Adj u v := by
    decide
  ext u v
  exact ⟨hn _ _ u.property v.property, False.elim⟩
theorem openComponentCount_eq : openComponentCount witness = 3 := by
  unfold openComponentCount
  rw [openShell_edgeless]
  let H : SimpleGraph (openShell witness) := ⊥
  let f := H.connectedComponentMk
  have hi : Function.Injective f := fun _ _ h =>
    SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h)
  have hs : Function.Surjective f := fun c =>
    SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) c
  calc
    Nat.card H.ConnectedComponent = Nat.card (openShell witness) :=
      (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm
    _ = 3 := by
      rw [openShell_eq]
      rw [Nat.card_eq_fintype_card]
      decide

def small : Finset (Fin 7) := {0, 2, 4}
def nonminimum : Finset (Fin 7) := {1, 2, 3, 4}
theorem witness_not_wellTotal : ¬ WellTotal witness := by
  have ht : Total witness nonminimum := by
    unfold Total
    decide
  have hs : Total witness small := by
    unfold Total
    decide
  have hw : ∀ y : Fin 7, y ∈ nonminimum →
      ∃ x : Fin 7, ∀ z : Fin 7, z ∈ nonminimum → witness.Adj x z → z = y := by
    decide
  intro h
  have hmin : ∀ E ⊆ nonminimum, Total witness E → E = nonminimum := by
    intro E hE htot
    refine le_antisymm hE ?_
    intro y hy
    obtain ⟨x, hx⟩ := hw y hy
    obtain ⟨z, hz, ha⟩ := htot x
    exact (hx z (hE hz) ha) ▸ hz
  have hcard := h nonminimum ht hmin small hs
  exact (by decide : ¬ nonminimum.card ≤ small.card) hcard

private theorem zero_one_bound :
    (edgeNeighborhoodComplement witness 0 1).card = 4 := by
  classical
  have hc : edgeNeighborhoodComplement witness 0 1 = {0, 1, 2, 3} := by
    have h : ∀ x : Fin 7, ((0 : Fin 7) ≠ x ∧ ¬ witness.Adj 0 x) ∨
        ((1 : Fin 7) ≠ x ∧ ¬ witness.Adj 1 x) ↔ x ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := by
      decide
    ext x
    simpa only [edgeNeighborhoodComplement, mem_filter, mem_univ, true_and,
      SimpleGraph.compl_adj] using h x
  rw [hc]
  decide

theorem four_mem_bounds : 4 ∈ edgeBoundValues witness := by
  classical
  unfold edgeBoundValues
  refine mem_image.mpr ⟨(0, 1), mem_filter.mpr ⟨by simp, ?_⟩, zero_one_bound⟩
  exact (witness.compl_adj 0 1).mpr ⟨by decide, by decide⟩

private def compNbr (u v : Fin 7) : Finset (Fin 7) :=
  univ.filter fun z => (u ≠ z ∧ ¬ witness.Adj u z) ∨ (v ≠ z ∧ ¬ witness.Adj v z)

private theorem compNbr_eq (u v : Fin 7) :
    edgeNeighborhoodComplement witness u v = compNbr u v := by
  classical
  ext z
  simp only [edgeNeighborhoodComplement, compNbr, mem_filter, mem_univ, true_and,
    SimpleGraph.compl_adj]

theorem min_bound_eq (h : (edgeBoundValues witness).Nonempty) :
    (edgeBoundValues witness).min' h = 4 := by
  classical
  apply le_antisymm (Finset.min'_le _ _ four_mem_bounds)
  have hmin := Finset.min'_mem _ h
  unfold edgeBoundValues at hmin
  obtain ⟨⟨u, v⟩, he, heq⟩ := mem_image.mp hmin
  have hle : ∀ u v : Fin 7, u ≠ v → ¬ witness.Adj u v → 4 ≤ (compNbr u v).card := by
    decide
  have ha := (witness.compl_adj u v).mp (mem_filter.mp he).2
  change (edgeNeighborhoodComplement witness u v).card = _ at heq
  change (edgeNeighborhoodComplement witness u v).card = (edgeBoundValues witness).min' h at heq
  exact heq ▸ (compNbr_eq u v).symm ▸ hle u v ha.1 ha.2

theorem closedComponentCount_eq : Nat.card (Component witness) = 1 := by
  have hAll : ∀ x : Fin 7, witness.degree x = 2 ∨
      ∃ y, witness.degree y = 2 ∧ witness.Adj x y := by decide
  let root : shell witness := ⟨0, hAll 0⟩
  have hc : ∀ x : shell witness, cls witness x = cls witness root := by
    intro x
    apply SimpleGraph.ConnectedComponent.sound
    obtain ⟨p⟩ := witness_connected.preconnected x.val root.val
    exact ⟨p.induce _ (fun y _ => hAll y)⟩
  let : Unique (Component witness) :=
    { default := cls witness root
      uniq := fun c => SimpleGraph.ConnectedComponent.ind hc c }
  simp

/-- This refutes the open-neighborhood formulation, not the closed formulation
proved in `conjecture325_catalogue`. -/
theorem refutes_open_reading :
    ∃ (G : SimpleGraph (Fin 7)) (d : DecidableRel G.Adj),
      letI := d
      G.Connected ∧ ∃ h : (edgeBoundValues G).Nonempty,
        (edgeBoundValues G).min' h ≤ 1 + openComponentCount G ∧ ¬ WellTotal G := by
  refine ⟨witness, inferInstance, witness_connected, ⟨4, four_mem_bounds⟩, ?_,
    witness_not_wellTotal⟩
  rw [openComponentCount_eq]
  exact Finset.min'_le _ _ four_mem_bounds
#print axioms refutes_open_reading
end Wowii325.OpenReading
