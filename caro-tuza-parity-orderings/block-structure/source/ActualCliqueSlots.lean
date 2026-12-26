/- SPDX-License-Identifier: MIT -/
import ActualOneSumOrder
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section
namespace ParityBlock
variable {V : Type*} [DecidableEq V]

def lowerSet (S : Finset V) (f : V → ℤ) (v : V) : Finset V :=
  S.filter (fun u => f u < f v)

def lowerNumber (S : Finset V) (f : V → ℤ) (v : V) : ℕ :=
  (lowerSet S f v).card

omit [DecidableEq V] in
theorem lowerNumber_lt_card (S : Finset V) (f : V → ℤ) {v : V} (hv : v ∈ S) :
    lowerNumber S f v < S.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro h
  have hmem : v ∈ lowerSet S f v := h.symm ▸ hv
  simp [lowerSet] at hmem

omit [DecidableEq V] in
theorem lowerNumber_lt_of_rank_lt {S : Finset V} {f : V → ℤ} {x y : V}
    (hx : x ∈ S) (hxy : f x < f y) :
    lowerNumber S f x < lowerNumber S f y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro u hu
    simp only [lowerSet,Finset.mem_filter] at hu ⊢
    exact ⟨hu.1,lt_trans hu.2 hxy⟩
  · intro h
    have hy : x ∈ lowerSet S f y := Finset.mem_filter.mpr ⟨hx,hxy⟩
    have hbad : x ∈ lowerSet S f x := h.symm ▸ hy
    simp [lowerSet] at hbad

def rankPosition (S : Finset V) (f : V → ℤ) (v : S) : Fin S.card :=
  ⟨lowerNumber S f v,lowerNumber_lt_card S f v.property⟩

omit [DecidableEq V] in
theorem rankPosition_injective {S : Finset V} {f : V → ℤ} (hf : RankDistinct S f) :
    Function.Injective (rankPosition S f) := by
  intro x y h
  have heq : lowerNumber S f x = lowerNumber S f y := congrArg Fin.val h
  apply Subtype.ext
  apply hf x x.property y y.property
  rcases lt_trichotomy (f x) (f y) with hlt | he | hgt
  · have hl := lowerNumber_lt_of_rank_lt x.property hlt
    omega
  · exact he
  · have hl := lowerNumber_lt_of_rank_lt y.property hgt
    omega

omit [DecidableEq V] in
theorem rankPosition_bijective {S : Finset V} {f : V → ℤ} (hf : RankDistinct S f) :
    Function.Bijective (rankPosition S f) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨rankPosition_injective hf,?_⟩
  simp

def rankEquiv (S : Finset V) (f : V → ℤ) (hf : RankDistinct S f) : S ≃ Fin S.card :=
  Equiv.ofBijective (rankPosition S f) (rankPosition_bijective hf)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsCliquePiece (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

omit [DecidableEq V] in
theorem clique_lower_count {S : Finset V} {f : V → ℤ} {v : V}
    (hq : IsCliquePiece G S) (hv : v ∈ S) :
    rankCount G false S f v = lowerNumber S f v := by
  unfold rankCount lowerNumber
  congr 1
  ext u
  simp only [rankedNeighbors,lowerSet,Finset.mem_filter,comesBefore,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨hu,_,hlt⟩
    exact ⟨hu,hlt⟩
  · rintro ⟨hu,hlt⟩
    refine ⟨hu,hq v hv u hu ?_,hlt⟩
    intro h
    subst u
    exact lt_irrefl _ hlt

theorem clique_counts_add {S : Finset V} {f : V → ℤ} {v : V}
    (hq : IsCliquePiece G S) (hf : RankDistinct S f) (hv : v ∈ S) :
    rankCount G false S f v + rankCount G true S f v = S.card-1 := by
  have hU : rankedNeighbors G false S f v ∪ rankedNeighbors G true S f v = S.erase v := by
    ext u
    simp only [rankedNeighbors,Finset.mem_union,Finset.mem_filter,Finset.mem_erase,
      comesBefore,Bool.false_eq_true,if_false,if_true]
    constructor
    · rintro (⟨hu,_,hlt⟩ | ⟨hu,_,hlt⟩)
      · refine ⟨?_,hu⟩
        intro h;subst u;exact lt_irrefl _ hlt
      · refine ⟨?_,hu⟩
        intro h;subst u;exact lt_irrefl _ hlt
    · rintro ⟨hne,hu⟩
      have hadj := hq v hv u hu hne.symm
      have he : f u ≠ f v := fun he => hne (hf u hu v hv he)
      rcases lt_or_gt_of_ne he with hlt | hgt
      · exact Or.inl ⟨hu,hadj,hlt⟩
      · exact Or.inr ⟨hu,hadj,hgt⟩
  have hd : Disjoint (rankedNeighbors G false S f v) (rankedNeighbors G true S f v) := by
    apply Finset.disjoint_left.mpr
    intro u hu ht
    simp only [rankedNeighbors,Finset.mem_filter,comesBefore,Bool.false_eq_true,if_false,if_true] at hu ht
    exact (lt_asymm hu.2.2 ht.2.2)
  unfold rankCount
  rw [←Finset.card_union_of_disjoint hd,hU,Finset.card_erase_of_mem hv]

theorem actual_clique_signature_from_rank {S : Finset V} {f : V → ℤ}
    (hq : IsCliquePiece G S) (hf : RankDistinct S f) (v : S) :
    orderSignature G S f v =
      signature (rankEquiv S f hf v).val (S.card-1-(rankEquiv S f hf v).val) := by
  have hs := clique_counts_add G hq hf v.property
  have hl := clique_lower_count G hq v.property (f := f)
  have hr : rankCount G true S f v = S.card-1-lowerNumber S f v := by omega
  unfold orderSignature
  rw [hl,hr]
  rfl

/-- Conversely every bijective assignment of vertices to ranks is
realized by an actual injective rank order. -/
def slotRank {S : Finset V} (e : S ≃ Fin S.card) (x : V) : ℤ :=
  if h : x ∈ S then (e ⟨x,h⟩).val else 0

theorem slotRank_distinct {S : Finset V} (e : S ≃ Fin S.card) :
    RankDistinct S (slotRank e) := by
  intro x hx y hy h
  simp only [slotRank,dif_pos hx,dif_pos hy,Int.ofNat_inj] at h
  exact congrArg Subtype.val (e.injective (Fin.ext h))

theorem slotRank_lowerNumber {S : Finset V} (e : S ≃ Fin S.card) (v : S) :
    lowerNumber S (slotRank e) v = (e v).val := by
  unfold lowerNumber
  calc
    (lowerSet S (slotRank e) v).card = (Finset.Iio (e v)).card := by
      apply Finset.card_bij (fun u hu => e ⟨u,(Finset.mem_filter.mp hu).1⟩)
      · intro u hu
        have hS : u ∈ S := (Finset.mem_filter.mp hu).1
        have hl : slotRank e u < slotRank e v := (Finset.mem_filter.mp hu).2
        simp only [slotRank,dif_pos hS,dif_pos v.property,Int.ofNat_lt] at hl
        exact Finset.mem_Iio.mpr hl
      · intro a ha b hb he
        exact congrArg Subtype.val (e.injective he)
      · intro i hi
        let u := e.symm i
        have he : e u = i := e.apply_symm_apply i
        have hu : u.val ∈ lowerSet S (slotRank e) v := by
          apply Finset.mem_filter.mpr
          refine ⟨u.property,?_⟩
          simp only [slotRank,dif_pos u.property,dif_pos v.property,Int.ofNat_lt]
          change (e u).val < (e v).val
          rw [he]
          change i < e v
          exact Finset.mem_Iio.mp hi
        exact ⟨u.val,hu,he⟩
    _ = (e v).val := Fin.card_Iio _

theorem actual_clique_signature_from_slots {S : Finset V} (hq : IsCliquePiece G S)
    (e : S ≃ Fin S.card) (v : S) :
    orderSignature G S (slotRank e) v =
      signature (e v).val (S.card-1-(e v).val) := by
  have hs := clique_counts_add G hq (slotRank_distinct e) v.property
  have hl := (clique_lower_count G hq v.property (f := slotRank e)).trans (slotRank_lowerNumber e v)
  have hr : rankCount G true S (slotRank e) v = S.card-1-(e v).val := by omega
  unfold orderSignature
  rw [hl,hr]

/-- Exact actual clique order ↔ bijective rank-slot assignment, for
arbitrary designated full profiles (thus including a fixed parent
signature and arbitrary signature costs). -/
theorem actual_clique_profile_iff_slots {S : Finset V} (hq : IsCliquePiece G S)
    (target : S → Sig) :
    (∃ f : V → ℤ, RankDistinct S f ∧ ∀ v : S, orderSignature G S f v = target v) ↔
    (∃ e : S ≃ Fin S.card, ∀ v : S,
      signature (e v).val (S.card-1-(e v).val) = target v) := by
  constructor
  · rintro ⟨f,hf,ht⟩
    exact ⟨rankEquiv S f hf,fun v => (actual_clique_signature_from_rank G hq hf v).symm.trans (ht v)⟩
  · rintro ⟨e,he⟩
    exact ⟨slotRank e,slotRank_distinct e,fun v => (actual_clique_signature_from_slots G hq e v).trans (he v)⟩


/-- The exact attainable cost with a fixed parent signature and arbitrary
per-child signature profiles is unchanged by replacing actual clique
orders by bijective slot assignments. -/
theorem actual_clique_cost_iff_slots {S : Finset V} (hq : IsCliquePiece G S)
    (r : S) (t : Sig) (cost : S → Sig → ℕ) (c : ℕ) :
    (∃ f : V → ℤ, RankDistinct S f ∧ orderSignature G S f r = t ∧
      (∑ v : S, if v = r then 0 else cost v (orderSignature G S f v)) = c) ↔
    (∃ e : S ≃ Fin S.card, signature (e r).val (S.card-1-(e r).val) = t ∧
      (∑ v : S, if v = r then 0 else cost v
        (signature (e v).val (S.card-1-(e v).val))) = c) := by
  constructor
  · rintro ⟨f,hf,hr,hc⟩
    refine ⟨rankEquiv S f hf,(actual_clique_signature_from_rank G hq hf r).symm.trans hr,?_⟩
    simpa only [←actual_clique_signature_from_rank G hq hf] using hc
  · rintro ⟨e,hr,hc⟩
    refine ⟨slotRank e,slotRank_distinct e,
      (actual_clique_signature_from_slots G hq e r).trans hr,?_⟩
    simpa only [actual_clique_signature_from_slots G hq e] using hc

#print axioms rankPosition_injective
#print axioms rankPosition_bijective
#print axioms clique_lower_count
#print axioms clique_counts_add
#print axioms actual_clique_signature_from_rank
#print axioms slotRank_distinct
#print axioms slotRank_lowerNumber
#print axioms actual_clique_signature_from_slots
#print axioms actual_clique_profile_iff_slots
#print axioms actual_clique_cost_iff_slots
end ParityBlock
