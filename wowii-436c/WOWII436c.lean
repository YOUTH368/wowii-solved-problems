/- SPDX-License-Identifier: MIT -/
import Mathlib


open Finset
namespace Wowii436c
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def leaves : Finset V := univ.filter (fun v => G.degree v = 1)
def near (I : Finset V) (v : V) := I.filter (G.Adj v)
def twoInd (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, G.Adj x y → G.Adj x z → y = z

def nd (v : V) : Prop :=
  ∃ w, G.Adj v w ∧ insert w (G.neighborFinset w) ⊆ insert v (G.neighborFinset v)

def cutoff (t : ℕ) : Finset V := univ.filter (fun v => t + G.degree v ≤ Fintype.card V)

noncomputable section

theorem inside_bound {I : Finset V} (h : twoInd G I) {x : V} (hx : x ∈ I) :
    (near G I x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  exact h x hx y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 (mem_filter.mp hy).2
    (mem_filter.mp hz).2

theorem degree_parts (I : Finset V) (x : V) :
    (near G I x).card + (near G (univ \ I) x).card = G.degree x := by
  classical
  have he : (((G.neighborFinset x).filter (· ∈ I))) = near G I x := by
    ext y; simp [near, and_comm]
  have hf : (((G.neighborFinset x).filter (· ∉ I))) = near G (univ \ I) x := by
    ext y; simp [near, and_comm]
  simpa only [he, hf, G.card_neighborFinset_eq_degree] using
    (Finset.card_filter_add_card_filter_not (s := G.neighborFinset x) (p := fun y => y ∈ I))

theorem degree_bound {I : Finset V} (h : twoInd G I) {x : V} (hx : x ∈ I) :
    I.card + G.degree x ≤ Fintype.card V + 1 := by
  have h₁ := inside_bound G h hx
  have h₂ := degree_parts G I x
  have h₃ := card_le_card (filter_subset (G.Adj x) (univ \ I))
  have h₄ := card_sdiff_add_card_eq_card (subset_univ I)
  rw [card_univ] at h₄
  change (near G (univ \ I) x).card ≤ ((univ : Finset V) \ I).card at h₃
  omega

theorem neighbor_leaf {u v : V} (hu : u ∈ leaves G) (h : G.Adj u v) :
    ∀ w, G.Adj u w → w = v := by
  have hd := (mem_filter.mp hu).2
  obtain ⟨y, _, hy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
  intro w hw
  exact (hy w hw).trans (hy v h).symm

theorem leaf_dominator {u v : V} (hu : u ∈ leaves G) (h : G.Adj u v) :
    nd G v := by
  refine ⟨u, h.symm, ?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact mem_insert_of_mem ((G.mem_neighborFinset v _).mpr h.symm)
  · have e := neighbor_leaf G hu h w ((G.mem_neighborFinset u w).mp hw)
    exact mem_insert.mpr (Or.inl e)

theorem core {I : Finset V} (hi : twoInd G I)
    (hMax : ∀ J : Finset V, twoInd G J → J.card ≤ I.card)
    (hTie : ∀ J : Finset V, twoInd G J → J.card = I.card →
      (J ∩ leaves G).card ≤ (I ∩ leaves G).card)
    (hN : 3 < Fintype.card V) (hp : (leaves G).Nonempty)
    (hLeaf : ∀ u v, u ∈ leaves G → v ∈ leaves G → ¬ G.Adj u v)
    (hBig : ∃ v, 2 ≤ G.degree v)
    (hHH : ∃ v, Fintype.card V ≤ G.degree v + (leaves G).card)
    (hD : ∀ u v, nd G u → nd G v → ¬ G.Adj u v) :
    I.card ≤ (cutoff G I.card).card := by
  classical
  by_contra hn
  have hxE : ∃ x ∈ I, x ∉ cutoff G I.card := by
    by_contra he
    apply hn
    apply card_le_card
    intro x hx
    by_contra hx'
    exact he ⟨x,hx,hx'⟩
  obtain ⟨x,hx,hx'⟩ := hxE
  have hdegSum : I.card + G.degree x = Fintype.card V + 1 := by
    have hbd := degree_bound G hi hx
    simp only [cutoff, mem_filter, mem_univ, true_and, not_le] at hx'
    omega
  have h₁ := inside_bound G hi hx
  have h₂ := degree_parts G I x
  have h₃ := card_le_card (filter_subset (G.Adj x) (univ \ I))
  have h₄ := card_sdiff_add_card_eq_card (subset_univ I)
  rw [card_univ] at h₄
  change (near G (univ \ I) x).card ≤ ((univ : Finset V) \ I).card at h₃
  have hXin : (near G I x).card = 1 := by omega
  have hXall : near G (univ \ I) x = univ \ I := by
    have hle : ((univ : Finset V) \ I).card ≤ (near G (univ \ I) x).card := by omega
    exact eq_of_subset_of_card_le (filter_subset _ _) hle
  have hXout : ∀ v, v ∉ I → G.Adj x v := by
    intro v hv
    have hv' : v ∈ near G (univ \ I) x := by rw [hXall]; simp [hv]
    exact (mem_filter.mp hv').2
  have hIlt : I.card < Fintype.card V := by
    by_contra h
    have hu : I = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ]; omega
    obtain ⟨v,hv⟩ := hBig
    have hv' : v ∈ I := by rw [hu]; exact mem_univ _
    have hb := degree_bound G hi hv'
    omega
  have hxNL : x ∉ leaves G := by
    intro h
    have h' := (mem_filter.mp h).2
    omega
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hXin
  have hyI : y ∈ I := by
    have : y ∈ near G I x := by rw [hy]; simp
    exact (mem_filter.mp this).1
  have hxy : G.Adj x y := by
    have : y ∈ near G I x := by rw [hy]; simp
    exact (mem_filter.mp this).2
  have hxD : nd G x := by
    refine ⟨y,hxy,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_insert_of_mem ((G.mem_neighborFinset x _).mpr hxy)
    have hyw := (G.mem_neighborFinset y w).mp hw
    by_cases hwI : w ∈ I
    · have e := hi y hyI w hwI x hx hyw hxy.symm
      exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem ((G.mem_neighborFinset x w).mpr (hXout w hwI))
  have hPI : leaves G ⊆ I := by
    intro l hl
    by_contra hlI
    have hxl := hXout l hlI
    let J := insert l (I.erase x)
    have hlJ : l ∉ I.erase x := by simp [hlI]
    have hJcard : J.card = I.card := by
      rw [show J = insert l (I.erase x) from rfl, card_insert_of_notMem hlJ, card_erase_of_mem hx]
      have hpI := card_pos.mpr ⟨x,hx⟩
      omega
    have hxJ : x ∉ J := by simp [J, hxl.ne]
    have hJ : twoInd G J := by
      intro a ha b hb c hc hab hac
      have old (u v : V) (hu : u ∈ J) (hv : v ∈ J) (h : G.Adj u v) :
          u ∈ I ∧ v ∈ I := by
        rcases mem_insert.mp hu with e | hu
        · have hh : G.Adj l v := e ▸ h
          have ee := neighbor_leaf G hl hxl.symm v hh
          exact (hxJ (ee ▸ hv)).elim
        rcases mem_insert.mp hv with e | hv
        · have hh : G.Adj l u := e ▸ h.symm
          have ee := neighbor_leaf G hl hxl.symm u hh
          have hu' : u ∈ J := mem_insert_of_mem hu
          exact (hxJ (ee ▸ hu')).elim
        exact ⟨mem_of_mem_erase hu, mem_of_mem_erase hv⟩
      exact hi a (old a b ha hb hab).1 b (old a b ha hb hab).2 c
        (old a c ha hc hac).2 hab hac
    have hsub : I ∩ leaves G ⊆ J ∩ leaves G := by
      intro a ha
      obtain ⟨hai,hal⟩ := mem_inter.mp ha
      have hax : a ≠ x := fun e => hxNL (e ▸ hal)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hax,hai⟩),hal⟩
    have hproper : I ∩ leaves G ⊂ J ∩ leaves G := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
      intro e
      have hl' : l ∈ J ∩ leaves G := mem_inter.mpr ⟨mem_insert_self _ _,hl⟩
      exact hlI ((mem_inter.mp (e.symm ▸ hl')).1)
    exact (not_lt_of_ge (hTie J hJ hJcard)) (card_lt_card hproper)
  have hSupport : ∀ u ∈ leaves G, ∀ v, G.Adj u v → v ∈ I := by
    intro u hu v huv
    by_contra hv
    exact hD x v hxD (leaf_dominator G hu huv) (hXout v hv)
  have hNoOutside : ∀ v ∉ I, ∀ u ∈ leaves G, ¬ G.Adj v u := by
    intro v hv u hu h
    exact hv (hSupport u hu v h.symm)
  choose sup hs using (fun u : (leaves G : Set V) =>
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ((mem_filter.mp u.property).2)).exists)
  have hsupI (u : (leaves G : Set V)) : sup u ∈ I :=
    hSupport u.val u.property (sup u) (hs u)
  have hsupNL (u : (leaves G : Set V)) : sup u ∉ leaves G :=
    fun hu => hLeaf u.val (sup u) u.property hu (hs u)
  have hInject : Function.Injective sup := by
    intro a b e
    apply Subtype.ext
    exact hi (sup a) (hsupI a) a.val (hPI a.property) b.val (hPI b.property)
      (hs a).symm (e ▸ (hs b).symm)
  have hLeafBound : 2 * (leaves G).card ≤ I.card := by
    have hsub : Finset.image sup univ ⊆ I \ leaves G := by
      intro a ha
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact mem_sdiff.mpr ⟨hsupI u,hsupNL u⟩
    have h := card_le_card hsub
    rw [card_image_of_injective _ hInject, card_univ] at h
    change Fintype.card {v // v ∈ leaves G} ≤ _ at h
    rw [Fintype.card_coe] at h
    have he := card_sdiff_add_card_eq_card hPI
    omega
  have hPpos : 0 < (leaves G).card := card_pos.mpr hp
  have hSleaf : (leaves G).card + 2 ≤ I.card := by
    by_cases hh : (leaves G).card = 1
    · obtain ⟨l,hl⟩ := hp
      let v := sup ⟨l,hl⟩
      have hvl : G.Adj l v := hs ⟨l,hl⟩
      have hne : l ≠ v := hvl.ne
      have hcard : ((univ : Finset V) \ {l,v}).card ≥ 2 := by
        have h := card_sdiff_add_card_eq_card (subset_univ ({l,v} : Finset V))
        simp [hne] at h
        omega
      obtain ⟨a,b,ha,hb,hab⟩ := one_lt_card_iff.mp (by omega : 1 < ((univ : Finset V) \ {l,v}).card)
      have hla : l ≠ a := by have := (mem_sdiff.mp ha).2; simp at this; exact Ne.symm this.1
      have hlb : l ≠ b := by have := (mem_sdiff.mp hb).2; simp at this; exact Ne.symm this.1
      have hav : a ≠ v := by have := (mem_sdiff.mp ha).2; simp at this; exact this.2
      have hbv : b ≠ v := by have := (mem_sdiff.mp hb).2; simp at this; exact this.2
      have hnoa : ¬ G.Adj l a := fun e => hav (neighbor_leaf G hl hvl a e)
      have hnob : ¬ G.Adj l b := fun e => hbv (neighbor_leaf G hl hvl b e)
      have hthree : twoInd G ({l,a,b} : Finset V) := by
        intro i hi' j hj k hk hij hik
        simp only [mem_insert, mem_singleton] at hi' hj hk
        rcases hi' with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl <;>
          solve
          | rfl
          | exact (hij.ne rfl).elim
          | exact (hik.ne rfl).elim
          | exact (hnoa hij).elim
          | exact (hnoa hik).elim
          | exact (hnob hij).elim
          | exact (hnob hik).elim
          | exact (hnoa hij.symm).elim
          | exact (hnoa hik.symm).elim
          | exact (hnob hij.symm).elim
          | exact (hnob hik.symm).elim
      have hm := hMax _ hthree
      simp [hla,hlb,hab] at hm
      omega
    · omega
  obtain ⟨v,hv⟩ := hHH
  by_cases hvI : v ∈ I
  · have h := degree_bound G hi hvI
    omega
  · have hsub : G.neighborFinset v ⊆ (univ : Finset V) \ insert v (leaves G) := by
      intro u hu
      have ha := (G.mem_neighborFinset v u).mp hu
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      exact ⟨ha.ne.symm, fun hp' => hNoOutside v hvI u hp' ha⟩
    have hnL : v ∉ leaves G := fun h => hvI (hPI h)
    have hcard := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hcard
    have hadd := card_sdiff_add_card_eq_card (subset_univ (insert v (leaves G)))
    rw [card_insert_of_notMem hnL, card_univ] at hadd
    omega

#print axioms core
end
end Wowii436c


namespace Wowii436c

/-- A first sorted Havel–Hakimi step producing zero, on positive tail degrees.
The original maximum degree is Δ ≥ 2, so p also counts the ones before removing it. -/
theorem firstStep_zero {m Δ : ℕ} (d : Fin m → ℕ)
    (positive : ∀ i, 0 < d i) (sorted : Antitone d)
    (zero : ∃ i : Fin m, (if i.val < Δ then d i - 1 else d i) = 0) :
    let p := (Finset.univ.filter fun i => d i = 1).card
    1 ≤ p ∧ m + 1 - p ≤ Δ := by
  obtain ⟨i, hi⟩ := zero
  have hp := positive i
  by_cases hΔ : i.val < Δ
  · simp [hΔ] at hi
    have hi1 : d i = 1 := by omega
    have hs : Finset.Ici i ⊆ Finset.univ.filter (fun j => d j = 1) := by
      intro j hj
      have hle := sorted (Finset.mem_Ici.mp hj)
      have hpos := positive j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Ici] at hc
    have hib := i.isLt
    dsimp
    omega
  · simp [hΔ] at hi
    omega

#print axioms firstStep_zero
end Wowii436c



open Finset
namespace Wowii436c
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable section
def wp : ℕ :=
  ((range (Fintype.card V + 1)).filter (fun t => t ≤ (cutoff G t).card)).sup id

def dDelta : ℕ := by
  classical
  exact (univ : Finset V).sup (fun v => if nd G v then
    ((G.neighborFinset v).filter (nd G)).card else 0)

lemma wp_ge {t : ℕ} (h : t ≤ (cutoff G t).card) : t ≤ wp G := by
  apply Finset.le_sup (f := id)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.trans (card_filter_le _ _)) ), h⟩

/-- The cardinality cutoff equals the usual sorted-degree test at each positive rank. -/
theorem cutoff_iff_orderStatistic {m : ℕ} (e : Fin m ≃ V)
    (hs : Monotone (fun j => G.degree (e j))) (i : Fin m) :
    i.val + 1 ≤ (cutoff G (i.val + 1)).card ↔
      i.val + 1 + G.degree (e i) ≤ Fintype.card V := by
  classical
  let B : Finset (Fin m) := univ.filter
    (fun j => i.val + 1 + G.degree (e j) ≤ Fintype.card V)
  have hB : B.map e.toEmbedding = cutoff G (i.val + 1) := by
    ext v
    constructor
    · intro hv
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · intro hv
      apply mem_map.mpr
      refine ⟨e.symm v, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply v⟩
      rw [e.apply_symm_apply]
      exact (mem_filter.mp hv).2
  rw [← hB, card_map]
  constructor
  · intro h
    by_contra hn
    have hsub : B ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra hji
      have hm : G.degree (e i) ≤ G.degree (e j) := hs (le_of_not_gt hji)
      have hp : i.val + 1 + G.degree (e j) ≤ Fintype.card V := (mem_filter.mp hj).2
      omega
    have hle := card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega
  · intro h
    have hsub : Iic i ⊆ B := by
      intro j hj
      have hm : G.degree (e j) ≤ G.degree (e i) := hs (mem_Iic.mp hj)
      have hh : i.val + 1 + G.degree (e j) ≤ Fintype.card V := by omega
      exact mem_filter.mpr ⟨mem_univ _, hh⟩
    simpa [Fin.card_Iic] using card_le_card hsub

lemma wp_pos (h : 0 < Fintype.card V) : 1 ≤ wp G := by
  apply wp_ge G
  rw [cutoff]
  have hu : (univ : Finset V).filter (fun v => 1 + G.degree v ≤ Fintype.card V) = univ := by
    apply filter_true_of_mem
    intro v _
    have h := G.degree_lt_card_verts v
    omega
  rwa [hu,card_univ]

lemma dDelta_zero (h : dDelta G = 0) :
    ∀ u v, nd G u → nd G v → ¬ G.Adj u v := by
  classical
  intro u v hu hv huv
  have hp : 0 < ((G.neighborFinset u).filter (nd G)).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,hv⟩⟩
  have hd : (if nd G u then ((G.neighborFinset u).filter (nd G)).card else 0) ≤ dDelta G :=
    Finset.le_sup (f := fun v : V => if nd G v then ((G.neighborFinset v).filter (nd G)).card else 0) (mem_univ u)
  rw [if_pos hu, h] at hd
  omega

lemma wp_bound {I : Finset V} (hi : twoInd G I) : I.card ≤ wp G + 1 := by
  suffices I.card - 1 ≤ wp G by omega
  apply wp_ge G
  have hsub : I ⊆ cutoff G (I.card - 1) := by
    intro v hv
    have h := degree_bound G hi hv
    have hcard := card_pos.mpr ⟨v,hv⟩
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have h := card_le_card hsub
  omega

lemma best_exists :
    ∃ I : Finset V, twoInd G I ∧
      (∀ J, twoInd G J → J.card ≤ I.card) ∧
      (∀ J, twoInd G J → J.card = I.card → (J ∩ leaves G).card ≤ (I ∩ leaves G).card) := by
  classical
  let F := ((univ : Finset V).powerset).filter (twoInd G)
  have hmem (I : Finset V) : I ∈ F ↔ twoInd G I := by simp [F]
  have hf : F.Nonempty := ⟨∅, (hmem _).mpr (by simp [twoInd])⟩
  obtain ⟨K,hK,hmax⟩ := exists_max_image F Finset.card hf
  let H := F.filter (fun J => J.card = K.card)
  have hh : H.Nonempty := ⟨K,mem_filter.mpr ⟨hK,rfl⟩⟩
  obtain ⟨I,hI,hIs⟩ := exists_max_image H (fun J => (J ∩ leaves G).card) hh
  obtain ⟨hIF,hIC⟩ := mem_filter.mp hI
  refine ⟨I,(hmem _).mp hIF,?_,?_⟩
  · intro J hj
    rw [hIC]
    exact hmax _ ((hmem _).mpr hj)
  · intro J hj hj'
    exact hIs _ (mem_filter.mpr ⟨(hmem _).mpr hj,hj'.trans hIC⟩)

lemma no_adjacent_leaves (hG : G.Connected) (hN : 3 < Fintype.card V) :
    ∀ u v, u ∈ leaves G → v ∈ leaves G → ¬ G.Adj u v := by
  intro u v hu hv huv
  have closed {a b : V} (w : G.Walk a b) :
      a = u ∨ a = v → b = u ∨ b = v := by
    induction w with
    | nil => exact id
    | @cons a b c hab w ih =>
      intro h
      apply ih
      rcases h with e | e
      · exact Or.inr (neighbor_leaf G hu huv b (e ▸ hab))
      · exact Or.inl (neighbor_leaf G hv huv.symm b (e ▸ hab))
  have hall : (univ : Finset V) ⊆ {u,v} := by
    intro a _
    obtain ⟨w⟩ := hG.preconnected u a
    simpa only [mem_insert, mem_singleton] using closed w (Or.inl rfl)
  have h := card_le_card hall
  rw [card_univ,card_insert_of_notMem (by simpa using huv.ne),card_singleton] at h
  omega

lemma big_degree (hG : G.Connected) (hN : 3 < Fintype.card V) :
    ∃ v, 2 ≤ G.degree v := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra! hh
  obtain ⟨u⟩ := hG.nonempty
  have pos (v : V) : 0 < G.degree v := hG.preconnected.degree_pos_of_nontrivial v
  have all (v : V) : v ∈ leaves G := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := pos v; have k := hh v; omega
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (pos u)
  exact no_adjacent_leaves G hG hN u v (all u) (all v) huv

def SortedDegrees {m : ℕ} (e : Fin (m+1) ≃ V) : Prop :=
  Antitone (fun i => G.degree (e i))

def ZeroOnFirstStep {m : ℕ} (e : Fin (m+1) ≃ V) : Prop :=
  ∃ i : Fin m, (if i.val < G.degree (e 0) then G.degree (e i.succ) - 1
                 else G.degree (e i.succ)) = 0

lemma SortedDegrees.first_bound {m : ℕ} {e : Fin (m+1) ≃ V}
    (hs : SortedDegrees G e) (hG : G.Connected) (hN : 3 < Fintype.card V)
    (hz : ZeroOnFirstStep G e) :
    (leaves G).Nonempty ∧ Fintype.card V ≤ G.degree (e 0) + (leaves G).card := by
  classical
  let d : Fin m → ℕ := fun i => G.degree (e i.succ)
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ i, 0 < d i := fun i => hG.preconnected.degree_pos_of_nontrivial _
  have hsort : Antitone d := fun _ _ h => hs (Fin.succ_le_succ_iff.mpr h)
  have hx := firstStep_zero d hpos hsort hz
  let P : Finset (Fin m) := univ.filter (fun i => d i = 1)
  have htail : P.card ≤ (leaves G).card := by
    have he : Function.Injective (fun i : Fin m => e i.succ) :=
      fun _ _ h => Fin.succ_injective _ (e.injective h)
    have hsub : P.image (fun i => e i.succ) ⊆ leaves G := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    simpa [card_image_of_injective _ he] using card_le_card hsub
  have hcard : Fintype.card V = m+1 := by simpa using (Fintype.card_congr e).symm
  change 1 ≤ P.card ∧ m + 1 - P.card ≤ G.degree (e 0) at hx
  refine ⟨card_pos.mp (by omega),by omega⟩

/-- A stronger form of WOWII #436c: the only restriction on k is that k=1
    must be witnessed by the first Havel–Hakimi reduction of the sorted degrees.
    No assumptions are made about later steps. -/
theorem conjecture436c {m k : ℕ} (e : Fin (m+1) ≃ V)
    (hG : G.Connected) (hN : 3 < Fintype.card V) (hs : SortedDegrees G e)
    (hk : 1 ≤ k) (hz : k = 1 → ZeroOnFirstStep G e)
    (J : Finset V) (hj : twoInd G J) :
    J.card ≤ k * wp G + dDelta G := by
  classical
  have hg := wp_bound G hj
  have hpw := wp_pos G (by omega)
  by_cases h : k = 1
  · subst k
    simp only [one_mul]
    by_cases hd : dDelta G = 0
    · obtain ⟨I,hi,hmax,htie⟩ := best_exists G
      obtain ⟨hP,hfirst⟩ := SortedDegrees.first_bound G hs hG hN (hz rfl)
      have hc := core G hi hmax htie hN hP (no_adjacent_leaves G hG hN)
        (big_degree G hG hN) ⟨e 0,hfirst⟩ (dDelta_zero G hd)
      have hw := wp_ge G hc
      exact (hmax _ hj).trans (hw.trans (by omega))
    · omega
  · have hk2 : 2 ≤ k := by omega
    have hmul : 2 * wp G ≤ k * wp G := Nat.mul_le_mul_right _ hk2
    omega

#print axioms conjecture436c
end
end Wowii436c
