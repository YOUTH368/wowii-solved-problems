import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace RegsHyperSwitch

open scoped BigOperators

abbrev V := Fin 12
abbrev Edge := Finset V
abbrev Hypergraph := Finset Edge

def allEdges : Hypergraph := (Finset.univ : Finset V).powersetCard 3

def weight (v : V) : ℤ :=
  [196, 188, 164, 172, 601, 603, 609, 627, -799, -797, -791, -773][v.val]!

def edgeWeight (e : Edge) : ℤ := ∑ v ∈ e, weight v

def pos : Hypergraph := allEdges.filter (fun e => 0 < edgeWeight e)
def zero : Hypergraph :=
  {{0,4,9},{0,5,8},{1,5,10},{1,6,9},{2,6,11},{2,7,10},{3,4,11},{3,7,8}}
def red : Hypergraph := {{0,4,9},{1,5,10},{2,6,11},{3,7,8}}
def blue : Hypergraph := {{0,5,8},{1,6,9},{2,7,10},{3,4,11}}
def Gred : Hypergraph := pos ∪ red
def Gblue : Hypergraph := pos ∪ blue

def degree (H : Hypergraph) (v : V) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

def total (H : Hypergraph) : ℤ := ∑ e ∈ H, edgeWeight e

theorem total_eq_weighted_degree (H : Hypergraph) :
    total H = ∑ v : V, (degree H v : ℤ) * weight v := by
  unfold total edgeWeight degree
  calc
    _ = ∑ e ∈ H, ∑ v : V, if v ∈ e then weight v else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : V, ∑ e ∈ H, if v ∈ e then weight v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp

lemma total_eq_of_degree_eq {F H : Hypergraph}
    (hd : ∀ v, degree F v = degree H v) : total F = total H := by
  simp only [total_eq_weighted_degree, hd]

def triple (i j k : V) : Edge := {i,j,k}

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma zero_cert : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
    (weight i + weight j + weight k = 0 ↔ triple i j k ∈ zero) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma zero_cards : ∀ e ∈ zero, (e : Edge).card = 3 := by decide +kernel

lemma allEdges_iff_card (e : Edge) : e ∈ allEdges ↔ e.card = 3 := by
  simp [allEdges, Finset.mem_powersetCard]

lemma zero_exact : allEdges.filter (fun e => edgeWeight e = 0) = zero := by
  ext e
  have h : e.card = 3 ↔ ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = triple x y z :=
    Finset.card_eq_three
  by_cases he : e.card = 3
  · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := h.mp he
    have hsum : edgeWeight (triple i j k) = weight i + weight j + weight k := by
      simp [edgeWeight,triple,hij,hik,hjk,Finset.sum_insert,add_assoc]
    simpa only [Finset.mem_filter, allEdges_iff_card, he, true_and, hsum] using
      zero_cert i j k hij hik hjk
  · simp only [Finset.mem_filter, allEdges_iff_card, he, false_and, false_iff]
    exact fun hm => he (zero_cards e hm)

lemma mere_pos_valid : pos ⊆ allEdges := Finset.filter_subset _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma red_sub_zero : red ⊆ zero := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma blue_sub_zero : blue ⊆ zero := by decide +kernel

lemma zero_sound {e : Edge} (he : e ∈ zero) : e ∈ allEdges ∧ edgeWeight e = 0 := by
  rw [← zero_exact] at he
  exact Finset.mem_filter.mp he

lemma red_valid : Gred ⊆ allEdges :=
  Finset.union_subset mere_pos_valid (fun _ he => (zero_sound (red_sub_zero he)).1)

lemma blue_valid : Gblue ⊆ allEdges :=
  Finset.union_subset mere_pos_valid (fun _ he => (zero_sound (blue_sub_zero he)).1)

lemma pos_zero_disj : Disjoint pos zero := by
  apply Finset.disjoint_left.mpr
  intro e hp hz
  exact (ne_of_gt (Finset.mem_filter.mp hp).2) (zero_sound hz).2

lemma red_pos_disj : Disjoint pos red :=
  Finset.disjoint_left.mpr (fun _ hp hr =>
    (Finset.disjoint_left.mp pos_zero_disj) hp (red_sub_zero hr))

lemma blue_pos_disj : Disjoint pos blue :=
  Finset.disjoint_left.mpr (fun _ hp hr =>
    (Finset.disjoint_left.mp pos_zero_disj) hp (blue_sub_zero hr))

lemma red_zero : total red = 0 :=
  Finset.sum_eq_zero (fun _ he => (zero_sound (red_sub_zero he)).2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma red_degree : ∀ v, degree red v = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma blue_degree : ∀ v, degree blue v = 1 := by decide +kernel

def A (i : Fin 4) : V := ⟨i.val, by omega⟩
def B (i : Fin 4) : V := ⟨4+i.val, by omega⟩
def C (i : Fin 4) : V := ⟨8+i.val, by omega⟩
def R (i : Fin 4) : Edge := triple (A i) (B i) (C (i+1))
def S (i : Fin 4) : Edge := triple (A i) (B (i+1)) (C i)
def picked (D : Hypergraph) (e : Edge) : ℕ := if e ∈ D then 1 else 0

set_option maxRecDepth 20000 in
lemma links_A : ∀ i : Fin 4,
    zero.filter (fun e => A i ∈ e) = {R i, S i} ∧ R i ≠ S i := by decide +kernel

set_option maxRecDepth 20000 in
lemma links_B : ∀ i : Fin 4,
    zero.filter (fun e => B i ∈ e) = {R i, S (i+3)} ∧ R i ≠ S (i+3) := by decide +kernel

set_option maxRecDepth 20000 in
lemma red_enum : red = Finset.univ.image R := by decide +kernel

set_option maxRecDepth 20000 in
lemma blue_enum : blue = Finset.univ.image S := by decide +kernel

set_option maxRecDepth 20000 in
lemma zero_enum : zero = red ∪ blue := by decide +kernel

private lemma degree_eq_pair {D : Hypergraph} (hD : D ⊆ zero) (v : V)
    {e f : Edge} (hp : zero.filter (fun g => v ∈ g) = {e,f})
    (hne : e ≠ f) : degree D v = picked D e + picked D f := by
  unfold degree picked
  have h : D.filter (fun g => v ∈ g) = ({e,f} : Hypergraph).filter (· ∈ D) := by
    rw [← hp]
    ext g
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨hg, hv⟩ => ⟨⟨hD hg, hv⟩, hg⟩
    · exact fun ⟨⟨_, hv⟩, hg⟩ => ⟨hg,hv⟩
  rw [h]
  by_cases he : e ∈ D <;> by_cases hf : f ∈ D <;>
    simp [Finset.filter_insert, Finset.filter_singleton, he, hf, hne]

lemma classify_zero (D : Hypergraph) (hD : D ⊆ zero)
    (hd : ∀ v, degree D v = 1) : D = red ∨ D = blue := by
  have ha (i : Fin 4) : picked D (R i) + picked D (S i) = 1 := by
    rw [← degree_eq_pair hD (A i) (links_A i).1 (links_A i).2, hd]
  have hb (i : Fin 4) : picked D (R i) + picked D (S (i+3)) = 1 := by
    rw [← degree_eq_pair hD (B i) (links_B i).1 (links_B i).2, hd]
  have hs (i : Fin 4) : picked D (S i) = picked D (S (i+3)) := by
    linarith only [ha i, hb i]
  have hall (i : Fin 4) : picked D (S i) = picked D (S 0) := by
    have h₁ := hs 1
    have h₂ := hs 2
    have h₃ := hs 3
    change picked D (S 1) = picked D (S 0) at h₁
    change picked D (S 2) = picked D (S 1) at h₂
    change picked D (S 3) = picked D (S 2) at h₃
    fin_cases i
    · rfl
    · exact h₁
    · exact h₂.trans h₁
    · exact h₃.trans (h₂.trans h₁)
  by_cases h0 : S 0 ∈ D
  · right
    have hbAll (i : Fin 4) : S i ∈ D := by
      have h := hall i
      simpa [picked, h0] using h
    have hrNone (i : Fin 4) : R i ∉ D := by
      have h := ha i
      simp [picked, hbAll i] at h
      exact h
    ext e
    rw [blue_enum]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hz := hD he
      rw [zero_enum, Finset.mem_union, red_enum, blue_enum] at hz
      rcases hz with hr | hb
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact False.elim (hrNone i he)
      · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hb
        exact ⟨i,h⟩
    · rintro ⟨i,rfl⟩
      exact hbAll i
  · left
    have hbNone (i : Fin 4) : S i ∉ D := by
      have h := hall i
      simpa [picked, h0] using h
    have hrAll (i : Fin 4) : R i ∈ D := by
      have h := ha i
      simpa [picked, hbNone i] using h
    ext e
    rw [red_enum]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      have hz := hD he
      rw [zero_enum, Finset.mem_union, red_enum, blue_enum] at hz
      rcases hz with hr | hb
      · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hr
        exact ⟨i,h⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact False.elim (hbNone i he)
    · rintro ⟨i,rfl⟩
      exact hrAll i

lemma degree_union {F H : Hypergraph} (h : Disjoint F H) (v : V) :
    degree (F ∪ H) v = degree F v + degree H v := by
  simp only [degree, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr (fun _ he hf =>
    (Finset.disjoint_left.mp h) (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1)

lemma red_blue_same_degree (v : V) : degree Gred v = degree Gblue v := by
  rw [Gred, Gblue, degree_union red_pos_disj, degree_union blue_pos_disj,
    red_degree, blue_degree]

lemma pos_forced {H : Hypergraph} (hv : H ⊆ allEdges)
    (hd : ∀ v, degree H v = degree Gred v) :
    pos ⊆ H ∧ ∀ e ∈ H, 0 ≤ edgeWeight e := by
  have htotal := total_eq_of_degree_eq hd
  have htotal0 : total Gred = total pos := by
    rw [total, Gred, Finset.sum_union red_pos_disj]
    change total pos + total red = total pos
    rw [red_zero, add_zero]
  rw [htotal0] at htotal
  let C := H ∩ pos
  have hp := Finset.sum_sdiff (Finset.inter_subset_right : C ⊆ pos) (f := edgeWeight)
  have hh := Finset.sum_sdiff (Finset.inter_subset_left : C ⊆ H) (f := edgeWeight)
  have hpe : ∀ e ∈ pos \ C, 0 < edgeWeight e := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hhe : ∀ e ∈ H \ C, edgeWeight e ≤ 0 := by
    intro e he
    have heH := (Finset.mem_sdiff.mp he).1
    have hn := (Finset.mem_sdiff.mp he).2
    by_contra! h
    exact hn (Finset.mem_inter.mpr ⟨heH, Finset.mem_filter.mpr ⟨hv heH,h⟩⟩)
  have hnp := Finset.sum_nonneg (fun e he => (hpe e he).le)
  have hnh := Finset.sum_nonpos hhe
  simp only [total] at htotal
  have hsp : (∑ e ∈ pos \ C, edgeWeight e) = 0 := by linarith
  have hsh : (∑ e ∈ H \ C, edgeWeight e) = 0 := by linarith
  have Hsub : pos ⊆ H := by
    intro e he
    by_contra hn
    have hMem : e ∈ pos \ C := Finset.mem_sdiff.mpr ⟨he, fun ht =>
      hn (Finset.mem_inter.mp ht).1⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => (hpe a ha).le)).mp hsp e hMem
    exact (ne_of_gt (hpe e hMem)) hz
  refine ⟨Hsub, ?_⟩
  intro e he
  by_contra! h
  have hMem : e ∈ H \ C := Finset.mem_sdiff.mpr ⟨he, fun ht =>
    (not_lt_of_ge h.le) (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2⟩
  have hneg := (Finset.sum_neg_distrib (s := H \ C) (f := edgeWeight))
  rw [hsh, neg_zero] at hneg
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (f := fun a => -edgeWeight a)
    (fun a ha => neg_nonneg.mpr (hhe a ha))).mp hneg e hMem
  linarith

theorem only_two_realizations (H : Hypergraph) (hv : H ⊆ allEdges)
    (hd : ∀ v, degree H v = degree Gred v) : H = Gred ∨ H = Gblue := by
  have ⟨hpos, hn⟩ := pos_forced hv hd
  let D := H \ pos
  have hDH : D ∪ pos = H := Finset.sdiff_union_of_subset hpos
  have hdisj : Disjoint D pos := Finset.disjoint_left.mpr (fun _ he =>
    (Finset.mem_sdiff.mp he).2)
  have hDzero : D ⊆ zero := by
    intro e he
    rw [← zero_exact]
    obtain ⟨heH, hnp⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_filter.mpr ⟨hv heH, le_antisymm ?_ (hn e heH)⟩
    by_contra! h
    exact hnp (Finset.mem_filter.mpr ⟨hv heH,h⟩)
  have hDdeg (v : V) : degree D v = 1 := by
    have he := hd v
    rw [← hDH, degree_union hdisj, Gred, degree_union red_pos_disj, red_degree] at he
    omega
  rcases classify_zero D hDzero hDdeg with h | h
  · left
    rw [← hDH, h, Gred, Finset.union_comm]
  · right
    rw [← hDH, h, Gblue, Finset.union_comm]

set_option maxRecDepth 20000 in
lemma red_not_blue : Disjoint red blue := by decide +kernel

lemma edge_change : (Gred \ Gblue).card = 4 := by
  have h : Gred \ Gblue = red := by
    ext e
    simp only [Gred, Gblue, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact False.elim (hn (Or.inl h))
      · exact h
    · intro hr
      refine ⟨Or.inr hr, ?_⟩
      intro hh
      rcases hh with hp | hb
      · exact (Finset.disjoint_left.mp red_pos_disj) hp hr
      · exact (Finset.disjoint_left.mp red_not_blue) hr hb
  rw [h]
  decide

theorem no_step_of_size_three (H : Hypergraph) (hv : H ⊆ allEdges)
    (hd : ∀ v, degree H v = degree Gred v) (hs : (Gred \ H).card ≤ 3) :
    H = Gred := by
  rcases only_two_realizations H hv hd with h | h
  · exact h
  · rw [h, edge_change] at hs
    omega

def SmallStep (F H : Hypergraph) : Prop :=
  H ⊆ allEdges ∧ (∀ v, degree H v = degree F v) ∧ (F \ H).card ≤ 3

theorem no_small_path {H : Hypergraph}
    (hs : Relation.ReflTransGen SmallStep Gred H) : H = Gred := by
  induction hs with
  | refl => rfl
  | tail _ step ih =>
    rw [ih] at step
    exact no_step_of_size_three _ step.1 step.2.1 step.2.2

theorem rules_out_three_switch_connectivity :
    Gred ⊆ allEdges ∧ Gblue ⊆ allEdges ∧
    (∀ v, degree Gred v = degree Gblue v) ∧
    ¬ Relation.ReflTransGen SmallStep Gred Gblue := by
  refine ⟨red_valid, blue_valid, red_blue_same_degree, ?_⟩
  intro h
  have e := edge_change
  rw [no_small_path h, Finset.sdiff_self, Finset.card_empty] at e
  omega

#print axioms rules_out_three_switch_connectivity

end RegsHyperSwitch
