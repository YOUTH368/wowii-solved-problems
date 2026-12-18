import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace RegsHyperSwitchFamily

open scoped BigOperators
open Finset

def y (i : ℕ) : ℤ := 3^i

lemma y_strict : StrictMono y := by
  exact pow_right_strictMono₀ (show (1 : ℤ) < 3 by decide)

lemma y_step (i : ℕ) : y (i+1) = 3 * y i := by
  simp [y, pow_succ, mul_comm]

lemma y_pos (i : ℕ) : 0 < y i := by
  unfold y
  positivity

lemma sidon_ordered {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (h : y i + y j = y k + y l) : i = k ∧ j = l := by
  have hi := y_strict.monotone hij
  have hk := y_strict.monotone hkl
  have hj0 := y_pos j
  have hl0 := y_pos l
  have hjl : j = l := by
    rcases lt_trichotomy j l with hlt | heq | hlt
    · have hle := y_strict.monotone (show j+1 ≤ l by omega)
      rw [y_step] at hle
      have hp := y_pos k
      linarith
    · exact heq
    · have hle := y_strict.monotone (show l+1 ≤ j by omega)
      rw [y_step] at hle
      have hp := y_pos i
      linarith
  have hi' : y i = y k := by simpa [hjl] using h
  exact ⟨y_strict.injective hi', hjl⟩

lemma sidon {i j k l : ℕ} (h : y i + y j = y k + y l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with hij | hji
  · rcases le_total k l with hkl | hlk
    · exact Or.inl (sidon_ordered hij hkl h)
    · exact Or.inr (sidon_ordered hij hlk (by simpa [add_comm (y l) (y k)] using h))
  · rcases le_total k l with hkl | hlk
    · obtain ⟨hj, hi⟩ := sidon_ordered hji hkl (by simpa [add_comm (y j) (y i)] using h)
      exact Or.inr ⟨hi,hj⟩
    · obtain ⟨hj, hi⟩ := sidon_ordered hji hlk (by
        calc
          y j + y i = y i + y j := add_comm _ _
          _ = y k + y l := h
          _ = y l + y k := add_comm _ _)
      exact Or.inl ⟨hi,hj⟩


abbrev I (n : ℕ) := Fin (n+4)
abbrev V (n : ℕ) := Fin 3 × I n
abbrev Edge (n : ℕ) := Finset (V n)
abbrev HG (n : ℕ) := Finset (Edge n)

def A {n : ℕ} (i : I n) : V n := (0,i)
def B {n : ℕ} (i : I n) : V n := (1,i)
def C {n : ℕ} (i : I n) : V n := (2,i)

def triple {n : ℕ} (a b c : V n) : Edge n := {a,b,c}

def R {n : ℕ} (i : I n) : Edge n := triple (A i) (B i) (C (i+1))
def S {n : ℕ} (i : I n) : Edge n := triple (A i) (B (i+1)) (C i)

def offset (r : Fin 3) : ℤ := [1,3,-4][r.val]!

def M (n : ℕ) : ℤ := 7 * y (n+4)

def remW {n : ℕ} (v : V n) : ℤ :=
  if v.1 = 0 then -y v.2.val - y (v.2+1).val else y v.2.val

def w {n : ℕ} (v : V n) : ℤ := offset v.1 * M n + remW v

lemma rem_bounds {n : ℕ} (v : V n) : -2 * y (n+4) ≤ remW v ∧ remW v ≤ 2 * y (n+4) := by
  have h₁ : y v.2.val ≤ y (n+4) := y_strict.monotone (Nat.le_of_lt v.2.isLt)
  have h₂ : y (v.2+1).val ≤ y (n+4) := y_strict.monotone (Nat.le_of_lt (v.2+1).isLt)
  have hp := y_pos (n+4)
  have hp₁ := y_pos v.2.val
  have hp₂ := y_pos (v.2+1).val
  unfold remW
  split <;> constructor <;> linarith

lemma offset_zero : ∀ i j k : Fin 3, offset i + offset j + offset k = 0 ↔
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide +kernel

lemma distinct_colors {n : ℕ} {a b c : V n}
    (h : w a + w b + w c = 0) : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  apply (offset_zero a.1 b.1 c.1).mp
  have ha := rem_bounds a
  have hb := rem_bounds b
  have hc := rem_bounds c
  have hd : 0 < y (n+4) := y_pos _
  have he : (offset a.1 + offset b.1 + offset c.1) * M n =
      -(remW a + remW b + remW c) := by unfold w at h; linear_combination h
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hl | hg
  · have hle : offset a.1 + offset b.1 + offset c.1 ≤ -1 := by omega
    have hn' := mul_le_mul_of_nonneg_right hle (show 0 ≤ M n by unfold M; linarith)
    rw [he] at hn'
    unfold M at hn'
    linarith
  · have hle : 1 ≤ offset a.1 + offset b.1 + offset c.1 := by omega
    have hn' := mul_le_mul_of_nonneg_right hle (show 0 ≤ M n by unfold M; linarith)
    rw [he] at hn'
    unfold M at hn'
    linarith


lemma mixed_weight {n : ℕ} (i j k : I n) :
    w (A i) + w (B j) + w (C k) = y j.val + y k.val - (y i.val + y (i+1).val) := by
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [w, offset, remW, A, B, C, h₂]
  ring

lemma reorder {n : ℕ} (a b c : V n)
    (h₁ : a.1 ≠ b.1) (h₂ : a.1 ≠ c.1) (h₃ : b.1 ≠ c.1) :
    ∃ i j k : I n, triple a b c = triple (A i) (B j) (C k) := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨z,j⟩
  rcases c with ⟨t,k⟩
  fin_cases x <;> fin_cases z <;> fin_cases t <;> simp at h₁ h₂ h₃
  all_goals
    first
    | refine ⟨i,j,k, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto
    | refine ⟨i,k,j, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto
    | refine ⟨j,i,k, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto
    | refine ⟨j,k,i, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto
    | refine ⟨k,i,j, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto
    | refine ⟨k,j,i, ?_⟩; ext v; simp only [triple,A,B,C,mem_insert,mem_singleton]; tauto

def edgeWeight {n : ℕ} (e : Edge n) : ℤ := ∑ v ∈ e, w v

lemma edgeWeight_triple {n : ℕ} {a b c : V n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : edgeWeight (triple a b c) = w a + w b + w c := by
  simp [edgeWeight, triple, hab, hac, hbc, Finset.sum_insert, add_assoc]

lemma zero_classification {n : ℕ} {e : Edge n} (hcard : e.card = 3) (he : edgeWeight e = 0) :
    (∃ i : I n, e = R i) ∨ (∃ i : I n, e = S i) := by
  obtain ⟨a,b,c,hab,hac,hbc,hr⟩ := Finset.card_eq_three.mp hcard
  change e = triple a b c at hr
  have hh := he
  rw [hr, edgeWeight_triple hab hac hbc] at hh
  obtain ⟨h₁,h₂,h₃⟩ := distinct_colors hh
  obtain ⟨i,j,k,htr⟩ := reorder a b c h₁ h₂ h₃
  rw [hr, htr, edgeWeight_triple (by simp [A,B]) (by simp [A,C]) (by simp [B,C]),
    mixed_weight] at he
  have h : y j.val + y k.val = y i.val + y (i+1).val := by linarith
  rcases sidon h with ⟨hj,hk⟩ | ⟨hj,hk⟩
  · left
    exact ⟨i, by rw [hr, htr, Fin.ext hj, Fin.ext hk]; rfl⟩
  · right
    exact ⟨i, by rw [hr, htr, Fin.ext hj, Fin.ext hk]; rfl⟩

variable {n : ℕ}

@[simp] lemma A_mem_R (i j : I n) : A i ∈ R j ↔ i = j := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma B_mem_R (i j : I n) : B i ∈ R j ↔ i = j := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma C_mem_R (i j : I n) : C i ∈ R j ↔ i = j + 1 := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma A_mem_S (i j : I n) : A i ∈ S j ↔ i = j := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma B_mem_S (i j : I n) : B i ∈ S j ↔ i = j + 1 := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma C_mem_S (i j : I n) : C i ∈ S j ↔ i = j := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

lemma one_ne_zero : (1 : I n) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  change 1 % (n+4) = 0 % (n+4) at h'
  rw [Nat.mod_eq_of_lt (by omega : 1 < n+4), Nat.zero_mod] at h'
  omega

lemma not_fixed (i : I n) : i ≠ i+1 := by
  intro h
  have hh : (1 : I n) = 0 := by
    apply add_left_cancel (a := i)
    simpa only [add_zero] using h.symm
  exact one_ne_zero hh

lemma R_ne_S (i j : I n) : R i ≠ S j := by
  intro h
  have hA : A i ∈ S j := by rw [← h]; simp
  have hB : B i ∈ S j := by rw [← h]; simp
  rw [A_mem_S] at hA
  subst j
  exact not_fixed i ((B_mem_S i i).mp hB)

lemma R_inj : Function.Injective (@R n) := by
  intro i j h
  have hA : A i ∈ R j := by rw [← h]; simp
  exact (A_mem_R _ _).mp hA

lemma S_inj : Function.Injective (@S n) := by
  intro i j h
  have hA : A i ∈ S j := by rw [← h]; simp
  exact (A_mem_S _ _).mp hA

def red (n : ℕ) : HG n := Finset.univ.image R

def blue (n : ℕ) : HG n := Finset.univ.image S

def zero (n : ℕ) : HG n := red n ∪ blue n

lemma R_card (i : I n) : (R i).card = 3 := by
  apply Finset.card_eq_three.mpr
  exact ⟨A i, B i, C (i+1), by simp [A,B], by simp [A,C], by simp [B,C], rfl⟩

lemma S_card (i : I n) : (S i).card = 3 := by
  apply Finset.card_eq_three.mpr
  exact ⟨A i, B (i+1), C i, by simp [A,B], by simp [A,C], by simp [B,C], rfl⟩

lemma R_weight (i : I n) : edgeWeight (R i) = 0 := by
  rw [R, edgeWeight_triple (by simp [A,B]) (by simp [A,C]) (by simp [B,C]), mixed_weight]
  ring

lemma S_weight (i : I n) : edgeWeight (S i) = 0 := by
  rw [S, edgeWeight_triple (by simp [A,B]) (by simp [A,C]) (by simp [B,C]), mixed_weight]
  ring

lemma red_mem {e : Edge n} : e ∈ red n ↔ ∃ i : I n, e = R i := by
  simp [red, eq_comm]

lemma blue_mem {e : Edge n} : e ∈ blue n ↔ ∃ i : I n, e = S i := by
  simp [blue, eq_comm]

lemma zero_mem {e : Edge n} : e ∈ zero n ↔ (∃ i : I n, e = R i) ∨ (∃ i : I n, e = S i) := by
  simp only [zero, Finset.mem_union, red_mem, blue_mem]


def degree {n : ℕ} (H : HG n) (v : V n) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

def picked {n : ℕ} (D : HG n) (e : Edge n) : ℕ := if e ∈ D then 1 else 0

lemma links_A (i : I n) : (zero n).filter (fun e => A i ∈ e) = {R i,S i} := by
  ext e
  simp only [Finset.mem_filter, zero_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩,hm⟩
    · exact Or.inl (congrArg R ((A_mem_R i j).mp hm).symm)
    · exact Or.inr (congrArg S ((A_mem_S i j).mp hm).symm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨i,rfl⟩, (A_mem_R i i).mpr rfl⟩
    · exact ⟨Or.inr ⟨i,rfl⟩, (A_mem_S i i).mpr rfl⟩

lemma links_B (i : I n) : (zero n).filter (fun e => B (i+1) ∈ e) = {R (i+1),S i} := by
  ext e
  simp only [Finset.mem_filter, zero_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩,hm⟩
    · exact Or.inl (congrArg R ((B_mem_R (i+1) j).mp hm).symm)
    · have h : i = j := add_right_cancel ((B_mem_S _ _).mp hm)
      exact Or.inr (congrArg S h.symm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨_,rfl⟩, (B_mem_R _ _).mpr rfl⟩
    · exact ⟨Or.inr ⟨i,rfl⟩, (B_mem_S _ _).mpr rfl⟩

private lemma degree_eq_pair {D : HG n} (hD : D ⊆ zero n) (v : V n)
    {e f : Edge n} (hp : (zero n).filter (fun g => v ∈ g) = {e,f})
    (hne : e ≠ f) : degree D v = picked D e + picked D f := by
  unfold degree picked
  have h : D.filter (fun g => v ∈ g) = ({e,f} : HG n).filter (· ∈ D) := by
    rw [← hp]
    ext g
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨hg, hv⟩ => ⟨⟨hD hg, hv⟩, hg⟩
    · exact fun ⟨⟨_, hv⟩, hg⟩ => ⟨hg,hv⟩
  rw [h]
  by_cases he : e ∈ D <;> by_cases hf : f ∈ D <;>
    simp [Finset.filter_insert, Finset.filter_singleton, he, hf, hne]

lemma cyclic_constant (f : I n → ℕ) (h : ∀ i, f (i+1) = f i) (i : I n) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hh : (i.succ : I n) = i.castSucc + 1 := by
      apply Fin.ext
      rw [Fin.val_add]
      change i.val+1 = (i.val+1%(n+4)) % (n+4)
      have hi := i.isLt
      rw [Nat.mod_eq_of_lt (by omega : 1 < n+4), Nat.mod_eq_of_lt (by omega : i.val+1<n+4)]
    rw [hh]
    exact (h i.castSucc).trans ih

lemma classify_zero (D : HG n) (hD : D ⊆ zero n)
    (hd : ∀ v, degree D v = 1) : D = red n ∨ D = blue n := by
  have ha (i : I n) : picked D (R i) + picked D (S i) = 1 := by
    rw [← degree_eq_pair hD (A i) (links_A i) (R_ne_S i i), hd]
  have hb (i : I n) : picked D (R (i+1)) + picked D (S i) = 1 := by
    rw [← degree_eq_pair hD (B (i+1)) (links_B i) (R_ne_S (i+1) i), hd]
  have hs (i : I n) : picked D (S (i+1)) = picked D (S i) := by
    linarith only [ha (i+1), hb i]
  have hall (i : I n) : picked D (S i) = picked D (S 0) := cyclic_constant (fun j => picked D (S j)) hs i
  by_cases h0 : S (0 : I n) ∈ D
  · right
    have hbAll (i : I n) : S i ∈ D := by
      have h := hall i
      simpa [picked, h0] using h
    have hrNone (i : I n) : R i ∉ D := by
      have h := ha i
      simp [picked, hbAll i] at h
      exact h
    ext e
    rw [blue_mem]
    constructor
    · intro he
      rcases zero_mem.mp (hD he) with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact False.elim (hrNone i he)
      · exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact hbAll i
  · left
    have hbNone (i : I n) : S i ∉ D := by
      have h := hall i
      simpa [picked, h0] using h
    have hrAll (i : I n) : R i ∈ D := by
      have h := ha i
      simpa [picked, hbNone i] using h
    ext e
    rw [red_mem]
    constructor
    · intro he
      rcases zero_mem.mp (hD he) with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨i,rfl⟩
      · exact False.elim (hbNone i he)
    · rintro ⟨i,rfl⟩
      exact hrAll i


lemma degree_image_single (F : I n → Edge n) (v : V n) (i : I n)
    (h : ∀ j, v ∈ F j ↔ j = i) : degree (Finset.univ.image F) v = 1 := by
  unfold degree
  have hh : (Finset.univ.image F).filter (fun e => v ∈ e) = {F i} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j,rfl⟩,hv⟩
      rw [(h _).mp hv]
    · rintro rfl
      exact ⟨⟨i,rfl⟩, (h _).mpr rfl⟩
  rw [hh, Finset.card_singleton]

lemma index_eq (i j : I n) : i = j+1 ↔ j=i-1 := by
  rw [eq_comm (a := j), sub_eq_iff_eq_add]

lemma red_degree (v : V n) : degree (red n) v = 1 := by
  rcases v with ⟨c,i⟩
  fin_cases c
  · exact degree_image_single R (A i) i (fun j => (A_mem_R i j).trans eq_comm)
  · exact degree_image_single R (B i) i (fun j => (B_mem_R i j).trans eq_comm)
  · exact degree_image_single R (C i) (i-1) (fun j => (C_mem_R i j).trans (index_eq i j))

lemma blue_degree (v : V n) : degree (blue n) v = 1 := by
  rcases v with ⟨c,i⟩
  fin_cases c
  · exact degree_image_single S (A i) i (fun j => (A_mem_S i j).trans eq_comm)
  · exact degree_image_single S (B i) (i-1) (fun j => (B_mem_S i j).trans (index_eq i j))
  · exact degree_image_single S (C i) i (fun j => (C_mem_S i j).trans eq_comm)

def allEdges (n : ℕ) : HG n := (Finset.univ : Finset (V n)).powersetCard 3

lemma allEdges_iff_card (e : Edge n) : e ∈ allEdges n ↔ e.card = 3 := by
  simp [allEdges, Finset.mem_powersetCard]

lemma zero_exact : (allEdges n).filter (fun e => edgeWeight e = 0) = zero n := by
  ext e
  rw [Finset.mem_filter, allEdges_iff_card, zero_mem]
  constructor
  · exact fun ⟨h,hw⟩ => zero_classification h hw
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨R_card i,R_weight i⟩
    · exact ⟨S_card i,S_weight i⟩

def pos (n : ℕ) : HG n := (allEdges n).filter (fun e => 0 < edgeWeight e)

def Gred (n : ℕ) : HG n := pos n ∪ red n
def Gblue (n : ℕ) : HG n := pos n ∪ blue n

lemma pos_valid : pos n ⊆ allEdges n := Finset.filter_subset _ _

lemma red_zero_sub : red n ⊆ zero n := Finset.subset_union_left
lemma blue_zero_sub : blue n ⊆ zero n := Finset.subset_union_right

lemma zero_sound {e : Edge n} (he : e ∈ zero n) : e ∈ allEdges n ∧ edgeWeight e = 0 := by
  rw [← zero_exact] at he
  exact Finset.mem_filter.mp he

lemma red_valid : Gred n ⊆ allEdges n :=
  Finset.union_subset pos_valid (fun _ he => (zero_sound (red_zero_sub he)).1)

lemma blue_valid : Gblue n ⊆ allEdges n :=
  Finset.union_subset pos_valid (fun _ he => (zero_sound (blue_zero_sub he)).1)

lemma pos_zero_disj : Disjoint (pos n) (zero n) := by
  apply Finset.disjoint_left.mpr
  intro e hp hz
  exact (ne_of_gt (Finset.mem_filter.mp hp).2) (zero_sound hz).2

lemma red_pos_disj : Disjoint (pos n) (red n) :=
  Finset.disjoint_left.mpr (fun _ hp hr =>
    (Finset.disjoint_left.mp pos_zero_disj) hp (red_zero_sub hr))

lemma blue_pos_disj : Disjoint (pos n) (blue n) :=
  Finset.disjoint_left.mpr (fun _ hp hr =>
    (Finset.disjoint_left.mp pos_zero_disj) hp (blue_zero_sub hr))

lemma red_not_blue : Disjoint (red n) (blue n) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,rfl⟩ := red_mem.mp he
  obtain ⟨j,hj⟩ := blue_mem.mp hf
  exact (R_ne_S i j) hj

lemma red_card : (red n).card = n+4 := by
  unfold red
  rw [Finset.card_image_of_injective _ R_inj]
  simp

def total (H : HG n) : ℤ := ∑ e ∈ H, edgeWeight e

theorem total_eq_weighted_degree (H : HG n) :
    total H = ∑ v : V n, (degree H v : ℤ) * w v := by
  unfold total edgeWeight degree
  calc
    _ = ∑ e ∈ H, ∑ v : V n, if v ∈ e then w v else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : V n, ∑ e ∈ H, if v ∈ e then w v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp

lemma total_eq_of_degree_eq {F H : HG n}
    (hd : ∀ v, degree F v = degree H v) : total F = total H := by
  simp only [total_eq_weighted_degree, hd]

lemma red_zero : total (red n) = 0 :=
  Finset.sum_eq_zero (fun _ he => (zero_sound (red_zero_sub he)).2)

lemma degree_union {F H : HG n} (h : Disjoint F H) (v : V n) :
    degree (F ∪ H) v = degree F v + degree H v := by
  simp only [degree, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr (fun _ he hf =>
    (Finset.disjoint_left.mp h) (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1)

lemma red_blue_same_degree (v : V n) : degree (Gred n) v = degree (Gblue n) v := by
  rw [Gred, Gblue, degree_union red_pos_disj, degree_union blue_pos_disj,
    red_degree, blue_degree]

lemma pos_forced {H : HG n} (hv : H ⊆ (allEdges n))
    (hd : ∀ v, degree H v = degree (Gred n) v) :
    (pos n) ⊆ H ∧ ∀ e ∈ H, 0 ≤ edgeWeight e := by
  have htotal := total_eq_of_degree_eq hd
  have htotal0 : total (Gred n) = total (pos n) := by
    rw [total, Gred, Finset.sum_union red_pos_disj]
    change total (pos n) + total (red n) = total (pos n)
    rw [red_zero, add_zero]
  rw [htotal0] at htotal
  let C := H ∩ (pos n)
  have hp := Finset.sum_sdiff (Finset.inter_subset_right : C ⊆ (pos n)) (f := edgeWeight)
  have hh := Finset.sum_sdiff (Finset.inter_subset_left : C ⊆ H) (f := edgeWeight)
  have hpe : ∀ e ∈ (pos n) \ C, 0 < edgeWeight e := by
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
  have hsp : (∑ e ∈ (pos n) \ C, edgeWeight e) = 0 := by linarith
  have hsh : (∑ e ∈ H \ C, edgeWeight e) = 0 := by linarith
  have Hsub : (pos n) ⊆ H := by
    intro e he
    by_contra hn
    have hMem : e ∈ (pos n) \ C := Finset.mem_sdiff.mpr ⟨he, fun ht =>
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

theorem only_two_realizations (H : HG n) (hv : H ⊆ (allEdges n))
    (hd : ∀ v, degree H v = degree (Gred n) v) : H = (Gred n) ∨ H = (Gblue n) := by
  have ⟨hpos, hn⟩ := pos_forced hv hd
  let D := H \ (pos n)
  have hDH : D ∪ (pos n) = H := Finset.sdiff_union_of_subset hpos
  have hdisj : Disjoint D (pos n) := Finset.disjoint_left.mpr (fun _ he =>
    (Finset.mem_sdiff.mp he).2)
  have hDzero : D ⊆ (zero n) := by
    intro e he
    rw [← zero_exact]
    obtain ⟨heH, hnp⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_filter.mpr ⟨hv heH, le_antisymm ?_ (hn e heH)⟩
    by_contra! h
    exact hnp (Finset.mem_filter.mpr ⟨hv heH,h⟩)
  have hDdeg (v : V n) : degree D v = 1 := by
    have he := hd v
    rw [← hDH, degree_union hdisj, Gred, degree_union red_pos_disj, red_degree] at he
    omega
  rcases classify_zero D hDzero hDdeg with h | h
  · left
    rw [← hDH, h, Gred, Finset.union_comm]
  · right
    rw [← hDH, h, Gblue, Finset.union_comm]

lemma edge_change : ((Gred n) \ (Gblue n)).card = n+4 := by
  have h : (Gred n) \ (Gblue n) = (red n) := by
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
  exact red_card


def SmallStep (k : ℕ) (F H : HG n) : Prop :=
  H ⊆ allEdges n ∧ (∀ v, degree H v = degree F v) ∧ (F \ H).card ≤ k

theorem no_small_path {k : ℕ} (hk : k < n+4) {H : HG n}
    (hs : Relation.ReflTransGen (SmallStep k) (Gred n) H) : H = Gred n := by
  induction hs with
  | refl => rfl
  | tail _ step ih =>
    rw [ih] at step
    rcases only_two_realizations _ step.1 step.2.1 with h | h
    · exact h
    · have hb := step.2.2
      rw [h, edge_change] at hb
      omega

theorem arbitrarily_large_switches (k : ℕ) :
    let n := k
    (Gred n) ⊆ allEdges n ∧ (Gblue n) ⊆ allEdges n ∧
    (∀ v, degree (Gred n) v = degree (Gblue n) v) ∧
    ¬ Relation.ReflTransGen (SmallStep k) (Gred n) (Gblue n) := by
  refine ⟨red_valid, blue_valid, red_blue_same_degree, ?_⟩
  intro h
  have e := edge_change (n := k)
  rw [no_small_path (by omega : k < k+4) h, Finset.sdiff_self, Finset.card_empty] at e
  omega

#print axioms arbitrarily_large_switches

end RegsHyperSwitchFamily

namespace RegsHyperSwitchUniform

open Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Hyper (α : Type*) := Finset (Finset α)

def degree {α : Type*} [DecidableEq α] (H : Hyper α) (v : α) : ℕ :=
  (H.filter (v ∈ ·)).card

def Uniform {α : Type*} (k : ℕ) (H : Hyper α) : Prop :=
  ∀ e ∈ H, e.card = k

def padEdge (e : Finset α) : Finset (α ⊕ β) :=
  e.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ univ.map ⟨Sum.inr, Sum.inr_injective⟩

def stripEdge (e : Finset (α ⊕ β)) : Finset α :=
  univ.filter (fun v => Sum.inl v ∈ e)

omit [Fintype α] in
@[simp] lemma inl_mem_padEdge (a : α) (e : Finset α) :
    Sum.inl a ∈ (padEdge e : Finset (α ⊕ β)) ↔ a ∈ e := by
  simp [padEdge]

omit [Fintype α] in
@[simp] lemma inr_mem_padEdge (b : β) (e : Finset α) :
    Sum.inr b ∈ (padEdge e : Finset (α ⊕ β)) := by
  simp [padEdge]

@[simp] lemma strip_pad (e : Finset α) : stripEdge (padEdge (β := β) e) = e := by
  ext a
  simp [stripEdge]

lemma pad_strip (e : Finset (α ⊕ β)) (h : ∀ b, Sum.inr b ∈ e) :
    padEdge (stripEdge e) = e := by
  ext x
  cases x with
  | inl a => simp [stripEdge]
  | inr b => simp [h b]

lemma padEdge_injective : Function.Injective (padEdge : Finset α → Finset (α ⊕ β)) := by
  intro e f h
  simpa using congrArg stripEdge h

omit [Fintype α] in
@[simp] lemma padEdge_card (e : Finset α) :
    (padEdge (β := β) e).card = e.card + Fintype.card β := by
  rw [padEdge, card_union_of_disjoint]
  · simp
  · apply disjoint_left.mpr
    simp

def pad (H : Hyper α) : Hyper (α ⊕ β) := H.image padEdge
def strip (H : Hyper (α ⊕ β)) : Hyper α := H.image stripEdge

@[simp] lemma pad_card (H : Hyper α) : (pad (β := β) H).card = H.card :=
  card_image_of_injective _ padEdge_injective

omit [Fintype α] in
lemma pad_uniform {H : Hyper α} {k : ℕ} (h : Uniform k H) :
    Uniform (k + Fintype.card β) (pad (β := β) H) := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := mem_image.mp he
  rw [← hfe, padEdge_card, h f hf]

lemma pad_degree_left (H : Hyper α) (a : α) :
    degree (pad (β := β) H) (Sum.inl a) = degree H a := by
  have h : (pad H).filter ((Sum.inl a : α ⊕ β) ∈ ·) = pad (H.filter (a ∈ ·)) := by
    ext e
    simp only [pad, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨f,hf,rfl⟩,hm⟩
      exact ⟨f,⟨hf,(inl_mem_padEdge _ _).mp hm⟩,rfl⟩
    · rintro ⟨f,⟨hf,ha⟩,rfl⟩
      exact ⟨⟨f,hf,rfl⟩,(inl_mem_padEdge _ _).mpr ha⟩
  rw [degree, h, pad_card]
  rfl

lemma pad_degree_right (H : Hyper α) (b : β) :
    degree (pad H) (Sum.inr b) = H.card := by
  rw [degree, filter_true_of_mem (fun _ he => ?_), pad_card]
  obtain ⟨e, _, rfl⟩ := mem_image.mp he
  exact inr_mem_padEdge _ _

lemma sum_degrees {γ : Type*} [Fintype γ] [DecidableEq γ] (H : Hyper γ) :
    (∑ v : γ, degree H v) = ∑ e ∈ H, e.card := by
  calc
    _ = ∑ v : γ, ∑ e ∈ H, (if v ∈ e then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp [degree]
    _ = ∑ e ∈ H, ∑ v : γ, (if v ∈ e then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp

lemma card_of_degrees {γ : Type*} [Fintype γ] [DecidableEq γ] {H K : Hyper γ} {k : ℕ}
    (hk : 0 < k) (hH : Uniform k H) (hK : Uniform k K)
    (hd : ∀ v, degree H v = degree K v) : H.card = K.card := by
  have he : (∑ e ∈ H, e.card) = ∑ e ∈ K, e.card := by
    rw [← sum_degrees, ← sum_degrees]
    simp [hd]
  have hs (F : Hyper γ) (hF : Uniform k F) : (∑ e ∈ F, e.card) = F.card * k := by
    rw [sum_congr rfl (fun e he => hF e he)]
    simp
  rw [hs H hH, hs K hK] at he
  exact Nat.eq_of_mul_eq_mul_right hk he

lemma universal_of_degree {γ : Type*} [DecidableEq γ] {H : Hyper γ} {v : γ}
    (h : degree H v = H.card) (e : Finset γ) (he : e ∈ H) : v ∈ e := by
  have heq : H.filter (v ∈ ·) = H :=
    eq_of_subset_of_card_le (filter_subset _ _) h.ge
  have hh : e ∈ H.filter (v ∈ ·) := heq.symm ▸ he
  exact (mem_filter.mp hh).2

lemma pad_strip_hyper (H : Hyper (α ⊕ β)) (h : ∀ e ∈ H, ∀ b, Sum.inr b ∈ e) :
    pad (strip H) = H := by
  ext e
  simp only [pad, strip, mem_image]
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    simpa only [pad_strip _ (h _ hf)] using hf
  · intro he
    exact ⟨stripEdge e, ⟨e,he,rfl⟩, pad_strip _ (h _ he)⟩

@[simp] lemma strip_pad_hyper (H : Hyper α) : strip (pad (β := β) H) = H := by
  ext e
  simp only [strip, pad, mem_image]
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,he⟩
    rw [strip_pad] at he
    exact he ▸ hf
  · intro he
    exact ⟨padEdge e,⟨e,he,rfl⟩,strip_pad e⟩

lemma pad_difference (F H : Hyper α) :
    (pad (β := β) F \ pad (β := β) H).card = (F \ H).card := by
  change (F.image (padEdge (β := β)) \ H.image padEdge).card = _
  rw [← image_sdiff _ _ padEdge_injective, card_image_of_injective _ padEdge_injective]

theorem padded_fiber {F : Hyper α} (hF : Uniform 3 F) {H : Hyper (α ⊕ β)}
    (hH : Uniform (3 + Fintype.card β) H)
    (hd : ∀ v, degree H v = degree (pad F) v) :
    pad (strip H) = H ∧ Uniform 3 (strip H) ∧ ∀ v, degree (strip H) v = degree F v := by
  have hc := card_of_degrees (by omega) hH (pad_uniform hF) hd
  rw [pad_card] at hc
  have hu : ∀ e ∈ H, ∀ b : β, Sum.inr b ∈ e := by
    intro e he b
    apply universal_of_degree _ _ he
    rw [hd, pad_degree_right, hc]
  have heq := pad_strip_hyper H hu
  refine ⟨heq, ?_, ?_⟩
  · intro e he
    have hm : padEdge e ∈ H := heq ▸ mem_image_of_mem padEdge he
    have hk := hH _ hm
    rw [padEdge_card] at hk
    omega
  · intro v
    have hv := hd (Sum.inl v)
    rw [← heq, pad_degree_left, pad_degree_left] at hv
    exact hv

def SmallStep {γ : Type*} [DecidableEq γ] (k b : ℕ) (F H : Hyper γ) : Prop :=
  Uniform k H ∧ (∀ v, degree H v = degree F v) ∧ (F \ H).card ≤ b

lemma base_uniform {n : ℕ} {H : RegsHyperSwitchFamily.HG n}
    (h : H ⊆ RegsHyperSwitchFamily.allEdges n) : Uniform 3 H := by
  intro e he
  exact (RegsHyperSwitchFamily.allEdges_iff_card (e := e)).mp (h he)

lemma strip_step {n k : ℕ} {F G : Hyper (RegsHyperSwitchFamily.V n ⊕ β)}
    (hF : pad (strip F) = F) (hG : pad (strip G) = G)
    (h : SmallStep (3 + Fintype.card β) k F G) :
    RegsHyperSwitchFamily.SmallStep k (strip F) (strip G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hm : padEdge e ∈ G := by
      rw [← hG]
      exact mem_image_of_mem _ he
    have hc := h.1 _ hm
    rw [padEdge_card] at hc
    exact (RegsHyperSwitchFamily.allEdges_iff_card (e := e)).mpr (by omega)
  · intro v
    have hv := h.2.1 (Sum.inl v)
    rw [← hG, ← hF, pad_degree_left, pad_degree_left] at hv
    exact hv
  · have hc := pad_difference (β := β) (strip F) (strip G)
    rw [hF, hG] at hc
    rw [← hc]
    exact h.2.2

theorem arbitrarily_large_switches (u b : ℕ) :
    let F := pad (β := Fin u) (RegsHyperSwitchFamily.Gred b)
    let H := pad (β := Fin u) (RegsHyperSwitchFamily.Gblue b)
    Uniform (3+u) F ∧ Uniform (3+u) H ∧
    (∀ v, degree F v = degree H v) ∧ ¬ Relation.ReflTransGen (SmallStep (3+u) b) F H := by
  let R := RegsHyperSwitchFamily.Gred b
  let B := RegsHyperSwitchFamily.Gblue b
  have hR : Uniform 3 R := base_uniform RegsHyperSwitchFamily.red_valid
  have hB : Uniform 3 B := base_uniform RegsHyperSwitchFamily.blue_valid
  have hd := RegsHyperSwitchFamily.red_blue_same_degree (n := b)
  have hcard := card_of_degrees (by decide : 0 < 3) hR hB hd
  refine ⟨by simpa using pad_uniform (β := Fin u) hR,
    by simpa using pad_uniform (β := Fin u) hB, ?_, ?_⟩
  · intro v
    cases v with
    | inl a => rw [pad_degree_left, pad_degree_left]; exact hd a
    | inr a => rw [pad_degree_right, pad_degree_right, hcard]
  · intro hs
    change Relation.ReflTransGen (SmallStep (3+u) b) (pad (β := Fin u) R) (pad B) at hs
    have H (G : Hyper (RegsHyperSwitchFamily.V b ⊕ Fin u))
        (h : Relation.ReflTransGen (SmallStep (3+u) b) (pad R) G) :
        pad (strip G) = G ∧ (∀ v, degree G v = degree (pad R) v) ∧
          Relation.ReflTransGen (RegsHyperSwitchFamily.SmallStep b) R (strip G) := by
      induction h with
      | refl => exact ⟨by simp, fun _ => rfl, by rw [strip_pad_hyper]⟩
      | tail _ step ih =>
        obtain ⟨heq, hd, hpath⟩ := ih
        have hd' v := (step.2.1 v).trans (hd v)
        have heq' := (padded_fiber hR (by simpa using step.1) hd').1
        have ht := strip_step heq heq' (show SmallStep (3 + Fintype.card (Fin u)) b _ _ by simpa using step)
        exact ⟨heq', hd', hpath.tail ht⟩
    have hp := (H _ hs).2.2
    rw [strip_pad_hyper] at hp
    exact (RegsHyperSwitchFamily.arbitrarily_large_switches b).2.2.2 hp

theorem every_fixed_uniformity (k b : ℕ) (hk : 3 ≤ k) :
    ∃ F H : Hyper (RegsHyperSwitchFamily.V b ⊕ Fin (k-3)),
      Uniform k F ∧ Uniform k H ∧
      (∀ v, degree F v = degree H v) ∧ ¬ Relation.ReflTransGen (SmallStep k b) F H := by
  have he : 3+(k-3) = k := by omega
  simpa only [he] using
    (show ∃ F H : Hyper (RegsHyperSwitchFamily.V b ⊕ Fin (k-3)),
      Uniform (3+(k-3)) F ∧ Uniform (3+(k-3)) H ∧
      (∀ v, degree F v = degree H v) ∧
      ¬ Relation.ReflTransGen (SmallStep (3+(k-3)) b) F H from
      ⟨pad _, pad _, arbitrarily_large_switches (k-3) b⟩)


/-- Padding and contraction are inverse on these labeled degree fibers. -/
def fiberEquiv (F : Hyper α) (hF : Uniform 3 F) :
    {H : Hyper α // Uniform 3 H ∧ ∀ v, degree H v = degree F v} ≃
    {H : Hyper (α ⊕ β) // Uniform (3 + Fintype.card β) H ∧
      ∀ v, degree H v = degree (pad F) v} where
  toFun H := ⟨pad H.val, pad_uniform H.prop.1, by
    have hc := card_of_degrees (by decide : 0 < 3) H.prop.1 hF H.prop.2
    intro v
    cases v with
    | inl a => rw [pad_degree_left, pad_degree_left]; exact H.prop.2 a
    | inr a => rw [pad_degree_right, pad_degree_right, hc]⟩
  invFun H := ⟨strip H.val, (padded_fiber hF H.prop.1 H.prop.2).2⟩
  left_inv H := Subtype.ext (strip_pad_hyper H.val)
  right_inv H := Subtype.ext (padded_fiber hF H.prop.1 H.prop.2).1

theorem padded_only_two_realizations (n u : ℕ)
    (H : Hyper (RegsHyperSwitchFamily.V n ⊕ Fin u)) (hH : Uniform (3+u) H)
    (hd : ∀ v, degree H v = degree (pad (RegsHyperSwitchFamily.Gred n)) v) :
    H = pad (RegsHyperSwitchFamily.Gred n) ∨ H = pad (RegsHyperSwitchFamily.Gblue n) := by
  obtain ⟨hp, hu, hdeg⟩ := padded_fiber (base_uniform RegsHyperSwitchFamily.red_valid)
    (by simpa using hH) hd
  have hv : strip H ⊆ RegsHyperSwitchFamily.allEdges n := by
    intro e he
    exact (RegsHyperSwitchFamily.allEdges_iff_card (e := e)).mpr (hu e he)
  rcases RegsHyperSwitchFamily.only_two_realizations (strip H) hv hdeg with h | h
  · exact Or.inl (hp.symm.trans (congrArg pad h))
  · exact Or.inr (hp.symm.trans (congrArg pad h))

#print axioms fiberEquiv
#print axioms padded_only_two_realizations

#print axioms padded_fiber
#print axioms pad_difference
#print axioms every_fixed_uniformity

end RegsHyperSwitchUniform

namespace RegsHyperSwitchFamily
open Finset
variable {n : ℕ}

private lemma next_reverse {i j : I n} (h : i = j+1) (h' : i+1 = j) : False := by
  have he : i + (1+1 : I n) = i := by rw [← add_assoc, h', ← h]
  have hz : (1+1 : I n) = 0 := add_left_cancel (he.trans (add_zero i).symm)
  have hv := congrArg Fin.val hz
  rw [Fin.val_add] at hv
  change ((1 % (n+4) + 1 % (n+4)) % (n+4)) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n+4), Nat.mod_eq_of_lt (by omega : 1+1 < n+4)] at hv
  omega

private lemma weight_inj : Function.Injective (@w n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hc : offset a = offset b := by
    have hi := rem_bounds (a,i)
    have hj := rem_bounds (b,j)
    have hp := y_pos (n+4)
    have hh : (offset a - offset b) * M n = remW (b,j) - remW (a,i) := by
      unfold w at h
      simp only at h
      linear_combination h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · have hd : offset a - offset b ≤ -1 := by omega
      have hs := mul_le_mul_of_nonneg_right hd (show 0 ≤ M n by unfold M; linarith)
      rw [hh] at hs
      unfold M at hs
      linarith
    · have hd : 1 ≤ offset a - offset b := by omega
      have hs := mul_le_mul_of_nonneg_right hd (show 0 ≤ M n by unfold M; linarith)
      rw [hh] at hs
      unfold M at hs
      linarith
  have hab : a = b := by
    have hi : Function.Injective offset := by decide +kernel
    exact hi hc
  subst b
  have hm : remW (a,i) = remW (a,j) := by
    unfold w at h
    simp only at h
    linarith
  suffices i = j by subst j; rfl
  by_cases ha : a = 0
  · have he : y i.val + y (i+1).val = y j.val + y (j+1).val := by
      simp [remW, ha] at hm
      linarith
    rcases sidon he with h | h
    · exact Fin.ext h.1
    · exact (next_reverse (Fin.ext h.1) (Fin.ext h.2)).elim
  · exact Fin.ext (y_strict.injective (by simpa [remW, ha] using hm))

private lemma red_blue_pair {u v : V n} {i j : I n} (hn : u ≠ v)
    (huR : u ∈ R i) (hvR : v ∈ R i) (huS : u ∈ S j) (hvS : v ∈ S j) : False := by
  simp only [R,triple,mem_insert,mem_singleton] at huR hvR
  rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
  all_goals first
    | exact hn rfl
    | simp only [A_mem_S, B_mem_S, C_mem_S] at huS hvS
      first
      | exact not_fixed _ (by omega) 
      | exact next_reverse huS hvS
      | exact next_reverse hvS huS
      | subst j; exact not_fixed _ (by first | assumption | symm; assumption)
end RegsHyperSwitchFamily

namespace RegsHyperSwitchFamily
open Finset
variable {n : ℕ}

private def relEdge (p : V n ≃ V n) (e : Edge n) : Edge n :=
  e.map p.toEmbedding

private lemma mem_relEdge (p : V n ≃ V n) {e : Edge n} {v : V n} :
    v ∈ relEdge p e ↔ p.symm v ∈ e := by
  simp only [relEdge, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨_, h, p.apply_symm_apply v⟩

private lemma relEdge_inj (p : V n ≃ V n) : Function.Injective (relEdge p) :=
  Finset.map_injective _

private lemma swapEdge_mem (u v x : V n) (e : Edge n) :
    x ∈ relEdge (Equiv.swap u v) e ↔ Equiv.swap u v x ∈ e := by
  rw [mem_relEdge, Equiv.symm_swap]

private lemma swapEdge_comp (u v : V n) (e : Edge n) :
    relEdge (Equiv.swap u v) (relEdge (Equiv.swap u v) e) = e := by
  ext x
  simp only [swapEdge_mem, Equiv.swap_apply_self]

private lemma swapEdge_both {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∈ e) :
    relEdge (Equiv.swap u v) e = e := by
  ext x
  rw [swapEdge_mem, Equiv.swap_apply_def]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all

private lemma swapEdge_replace {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∉ e) :
    relEdge (Equiv.swap u v) e = insert v (e.erase u) := by
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  ext x
  rw [swapEdge_mem, Equiv.swap_apply_def]
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all [Finset.mem_erase]

private lemma swapEdge_weight {u v : V n} {e : Edge n} (hu : u ∈ e) (hv : v ∉ e) :
    edgeWeight (relEdge (Equiv.swap u v) e) + w u = edgeWeight e + w v := by
  rw [swapEdge_replace hu hv]
  simp only [edgeWeight]
  rw [Finset.sum_insert (fun h => hv (Finset.mem_of_mem_erase h))]
  have hh := Finset.sum_erase_add e (fun x => w x) hu
  linarith

private lemma red_nonneg {e : Edge n} (he : e ∈ Gred n) : 0 ≤ edgeWeight e := by
  rcases mem_union.mp he with hp | hr
  · exact (mem_filter.mp hp).2.le
  · rw [(zero_sound (red_zero_sub hr)).2]

private lemma red_of_positive {e : Edge n} (hc : e.card = 3) (hw : 0 < edgeWeight e) :
    e ∈ Gred n := mem_union_left _ (mem_filter.mpr ⟨(allEdges_iff_card _).mpr hc,hw⟩)

theorem degree_strict_of_weight_lt {u v : V n} (hlt : w u < w v) :
    degree (Gred n) u < degree (Gred n) v := by
  classical
  let p := Equiv.swap u v
  let D : V n → HG n := fun x => (Gred n).filter (fun e => x ∈ e)
  let q : Edge n ↪ Edge n := ⟨relEdge p, relEdge_inj p⟩
  have hne : u ≠ v := fun h => (ne_of_lt hlt) (congrArg w h)
  have hUV : (D u).map q ⊆ D v := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    obtain ⟨hfG, hfu⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨?_, ?_⟩
    · change relEdge p f ∈ Gred n
      by_cases hfv : v ∈ f
      · rw [show relEdge p f = f from swapEdge_both hfu hfv]
        exact hfG
      · apply red_of_positive
        · simpa [p,relEdge] using (allEdges_iff_card f).mp (red_valid hfG)
        · have hh := swapEdge_weight hfu hfv
          have hn := red_nonneg hfG
          change 0 < edgeWeight (relEdge (Equiv.swap u v) f)
          linarith
    · change v ∈ relEdge p f
      rw [mem_relEdge, show p.symm v = u by simp [p]]
      exact hfu
  have hProper : ∃ e ∈ D v, e ∉ (D u).map q := by
    obtain ⟨i, hi⟩ : ∃ i : I n, u ∈ S i := by
      have he : ((blue n).filter fun e => u ∈ e).Nonempty := by
        rw [← Finset.card_pos]
        change 0 < degree (blue n) u
        rw [blue_degree]
        decide
      obtain ⟨e, he⟩ := he
      obtain ⟨i,rfl⟩ := blue_mem.mp (mem_filter.mp he).1
      exact ⟨i,(mem_filter.mp he).2⟩
    obtain ⟨j, hj⟩ : ∃ j : I n, v ∈ R j := by
      have he : ((red n).filter fun e => v ∈ e).Nonempty := by
        rw [← Finset.card_pos]
        change 0 < degree (red n) v
        rw [red_degree]
        decide
      obtain ⟨e, he⟩ := he
      obtain ⟨j,rfl⟩ := red_mem.mp (mem_filter.mp he).1
      exact ⟨j,(mem_filter.mp he).2⟩
    by_cases hvi : v ∈ S i
    · have huj : u ∉ R j := fun huj => red_blue_pair hne huj hj hi hvi
      refine ⟨R j, mem_filter.mpr ⟨mem_union_right _ (red_mem.mpr ⟨j,rfl⟩), hj⟩, ?_⟩
      intro h
      obtain ⟨f,hf,hq⟩ := mem_map.mp h
      change relEdge p f = R j at hq
      have he : f = relEdge (Equiv.swap u v) (R j) := by
        rw [← hq, show p = Equiv.swap u v from rfl, swapEdge_comp]
      have hw := swapEdge_weight hj huj
      rw [Equiv.swap_comm v u, R_weight] at hw
      have hn := red_nonneg (mem_filter.mp hf).1
      rw [he] at hn
      linarith
    · refine ⟨relEdge p (S i), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · apply red_of_positive
        · simpa [relEdge] using S_card i
        · have hh := swapEdge_weight hi hvi
          rw [S_weight] at hh
          change 0 < edgeWeight (relEdge (Equiv.swap u v) (S i))
          linarith
      · rw [mem_relEdge, show p.symm v = u by simp [p]]
        exact hi
      · intro h
        obtain ⟨f,hf,hq⟩ := mem_map.mp h
        have he : f = S i := relEdge_inj p hq
        have hs : S i ∈ Gred n := he ▸ (mem_filter.mp hf).1
        rcases mem_union.mp hs with hp | hr
        · have hh := (mem_filter.mp hp).2
          rw [S_weight] at hh
          exact (lt_irrefl _) hh
        · exact (Finset.disjoint_left.mp red_not_blue) hr (blue_mem.mpr ⟨i,rfl⟩)
  have hss : (D u).map q ⊂ D v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hUV,fun he =>
      let ⟨x,hx,hn⟩ := hProper
      hn (he.symm ▸ hx)⟩
  have hcard := Finset.card_lt_card hss
  rw [Finset.card_map] at hcard
  exact hcard

theorem distinct_degrees : Function.Injective (@degree n (Gred n)) := by
  intro u v h
  by_contra hn
  rcases lt_or_gt_of_ne (fun hw => hn (weight_inj hw)) with hh | hh
  · exact (ne_of_lt (degree_strict_of_weight_lt hh)) h
  · exact (ne_of_gt (degree_strict_of_weight_lt hh)) h
end RegsHyperSwitchFamily

namespace RegsHyperSwitchFamily
open Finset
variable {n : ℕ}

private theorem relEdge_comp (p q : V n ≃ V n) (e : Edge n) :
    relEdge p (relEdge q e) = relEdge (q.trans p) e := by
  ext v
  simp only [mem_relEdge, Equiv.symm_trans_apply]

private theorem relEdge_symm (p : V n ≃ V n) (e : Edge n) :
    relEdge p.symm (relEdge p e) = e := by
  ext v
  simp only [mem_relEdge, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Relabel all vertices of a simple hypergraph by a permutation. -/
def relabel (p : V n ≃ V n) (H : HG n) : HG n :=
  H.map ⟨relEdge p, relEdge_inj p⟩

private theorem mem_relabel (p : V n ≃ V n) (H : HG n) (e : Edge n) :
    e ∈ relabel p H ↔ relEdge p.symm e ∈ H := by
  change e ∈ H.map (⟨relEdge p, relEdge_inj p⟩ : Edge n ↪ Edge n) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    simpa only [Function.Embedding.coeFn_mk, relEdge_symm] using hf
  · exact fun hf => ⟨_,hf,by
      change relEdge p (relEdge p.symm e) = e
      simpa only [Equiv.symm_symm] using relEdge_symm p.symm e⟩

private theorem relabel_comp (p q : V n ≃ V n) (H : HG n) :
    relabel p (relabel q H) = relabel (q.trans p) H := by
  ext e
  simp only [mem_relabel, relEdge_comp, Equiv.symm_trans]

theorem degree_relabel (p : V n ≃ V n) (H : HG n) (v : V n) :
    degree (relabel p H) v = degree H (p.symm v) := by
  unfold degree
  have he : (relabel p H).filter (fun e => v ∈ e) =
      relabel p (H.filter (fun e => p.symm v ∈ e)) := by
    ext e
    simp only [mem_filter, mem_relabel, mem_relEdge, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [he]
  exact card_map _

theorem Gred_Gblue_not_isomorphic (p : V n ≃ V n) :
    relabel p (Gred n) ≠ Gblue n := by
  intro h
  have hfix (v : V n) : p.symm v = v := by
    apply distinct_degrees
    rw [← degree_relabel, h, ← red_blue_same_degree]
  have hp : p = Equiv.refl (V n) := by
    apply Equiv.ext
    intro v
    simpa using (hfix (p v)).symm
  subst p
  have he : relabel (Equiv.refl (V n)) (Gred n) = Gred n := by
    ext e
    have he' : relEdge (Equiv.refl (V n)).symm e = e := by
      ext v
      simp only [mem_relEdge, Equiv.symm_symm, Equiv.refl_apply]
    rw [mem_relabel, he']
  have hh := edge_change (n := n)
  rw [← h, he, Finset.sdiff_self, Finset.card_empty] at hh
  omega

private theorem smallStep_relabel (p : V n ≃ V n) {k : ℕ} {F H : HG n}
    (hs : SmallStep k F H) : SmallStep k (relabel p F) (relabel p H) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hh := hs.1 (mem_relabel p H e |>.mp he)
    rw [allEdges_iff_card] at hh ⊢
    simpa [relEdge] using hh
  · intro v
    rw [degree_relabel, degree_relabel]
    exact hs.2.1 _
  · have he : relabel p F \ relabel p H = relabel p (F \ H) := by
      ext e
      simp only [mem_sdiff,mem_relabel]
    rw [he, relabel, card_map]
    exact hs.2.2

/-- A step on isomorphism classes can relabel the second representative before
comparison. Because a simultaneous relabeling preserves SmallStep, permitting
both representatives to change is equivalent. -/
def UnlabelledStep (k : ℕ) (F H : HG n) : Prop :=
  ∃ p : V n ≃ V n, SmallStep k F (relabel p H)

theorem no_small_unlabelled_path {k : ℕ} (hk : k < n+4) {H : HG n}
    (hs : Relation.ReflTransGen (UnlabelledStep k) (Gred n) H) :
    ∃ p : V n ≃ V n, relabel p H = Gred n := by
  induction hs with
  | refl =>
    refine ⟨Equiv.refl _, ?_⟩
    ext e
    have he : relEdge (Equiv.refl (V n)).symm e = e := by
      ext v
      simp only [mem_relEdge, Equiv.symm_symm, Equiv.refl_apply]
    rw [mem_relabel, he]
  | tail _ step ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := step
    have ht := smallStep_relabel p hq
    rw [hp,relabel_comp] at ht
    exact ⟨q.trans p,no_small_path hk (Relation.ReflTransGen.single ht)⟩

theorem arbitrarily_large_unlabelled_switches (k : ℕ) :
    (Gred k) ⊆ allEdges k ∧ (Gblue k) ⊆ allEdges k ∧
    (∀ v, degree (Gred k) v = degree (Gblue k) v) ∧
    ¬ Relation.ReflTransGen (UnlabelledStep k) (Gred k) (Gblue k) := by
  refine ⟨red_valid,blue_valid,red_blue_same_degree,?_⟩
  intro hs
  obtain ⟨p,hp⟩ := no_small_unlabelled_path (by omega : k < k+4) hs
  have eh := congrArg (relabel p.symm) hp
  rw [relabel_comp, Equiv.self_trans_symm] at eh
  apply Gred_Gblue_not_isomorphic p.symm
  rw [← eh]
  ext e
  have he : relEdge (Equiv.refl (V k)).symm e = e := by
    ext v
    simp only [mem_relEdge, Equiv.symm_symm, Equiv.refl_apply]
  rw [mem_relabel, he]

#print axioms distinct_degrees
#print axioms Gred_Gblue_not_isomorphic
#print axioms arbitrarily_large_unlabelled_switches
end RegsHyperSwitchFamily

namespace RegsHyperSwitchUniform
open Finset

section Relabel
variable {γ : Type*} [DecidableEq γ]

def renameEdge (p : γ ≃ γ) (e : Finset γ) : Finset γ := e.map p.toEmbedding

omit [DecidableEq γ] in
theorem mem_renameEdge (p : γ ≃ γ) {e : Finset γ} {v : γ} :
    v ∈ renameEdge p e ↔ p.symm v ∈ e := by
  simp only [renameEdge, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨_, h, p.apply_symm_apply v⟩

omit [DecidableEq γ] in
theorem renameEdge_inj (p : γ ≃ γ) : Function.Injective (renameEdge p) :=
  Finset.map_injective _

omit [DecidableEq γ] in
theorem renameEdge_comp (p q : γ ≃ γ) (e : Finset γ) :
    renameEdge p (renameEdge q e) = renameEdge (q.trans p) e := by
  ext v
  simp only [mem_renameEdge, Equiv.symm_trans_apply]

omit [DecidableEq γ] in
private theorem renameEdge_symm (p : γ ≃ γ) (e : Finset γ) :
    renameEdge p.symm (renameEdge p e) = e := by
  ext v
  simp only [mem_renameEdge, Equiv.symm_symm, Equiv.symm_apply_apply]

def rename (p : γ ≃ γ) (H : Hyper γ) : Hyper γ :=
  H.map ⟨renameEdge p, renameEdge_inj p⟩

omit [DecidableEq γ] in
theorem mem_rename (p : γ ≃ γ) (H : Hyper γ) (e : Finset γ) :
    e ∈ rename p H ↔ renameEdge p.symm e ∈ H := by
  change e ∈ H.map (⟨renameEdge p, renameEdge_inj p⟩ : Finset γ ↪ Finset γ) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    simpa only [Function.Embedding.coeFn_mk, renameEdge_symm] using hf
  · exact fun hf => ⟨_,hf,by
      change renameEdge p (renameEdge p.symm e) = e
      simpa only [Equiv.symm_symm] using renameEdge_symm p.symm e⟩

omit [DecidableEq γ] in
theorem rename_comp (p q : γ ≃ γ) (H : Hyper γ) :
    rename p (rename q H) = rename (q.trans p) H := by
  ext e
  simp only [mem_rename, renameEdge_comp, Equiv.symm_trans]

omit [DecidableEq γ] in
@[simp] theorem rename_id (H : Hyper γ) : rename (Equiv.refl γ) H = H := by
  ext e
  have he : renameEdge (Equiv.refl γ).symm e = e := by
    ext v
    simp only [mem_renameEdge, Equiv.symm_symm, Equiv.refl_apply]
  rw [mem_rename,he]

theorem degree_rename (p : γ ≃ γ) (H : Hyper γ) (v : γ) :
    degree (rename p H) v = degree H (p.symm v) := by
  unfold degree
  have he : (rename p H).filter (fun e => v ∈ e) =
      rename p (H.filter (fun e => p.symm v ∈ e)) := by
    ext e
    simp only [mem_filter, mem_rename, mem_renameEdge, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [he]
  exact card_map _

theorem smallStep_rename (p : γ ≃ γ) {k b : ℕ} {F H : Hyper γ}
    (hs : SmallStep k b F H) : SmallStep k b (rename p F) (rename p H) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hh := hs.1 _ ((mem_rename p H e).mp he)
    simpa [renameEdge] using hh
  · intro v
    rw [degree_rename, degree_rename]
    exact hs.2.1 _
  · have he : rename p F \ rename p H = rename p (F \ H) := by
      ext e
      simp only [mem_sdiff,mem_rename]
    rw [he, rename, card_map]
    exact hs.2.2

def UnlabelledStep (k b : ℕ) (F H : Hyper γ) : Prop :=
  ∃ p : γ ≃ γ, SmallStep k b F (rename p H)

/-- Normalize the labels successively to lift every quotient path to a
labelled path from the chosen initial representative. -/
theorem lift_unlabelled_path {k b : ℕ} {F H : Hyper γ}
    (hs : Relation.ReflTransGen (UnlabelledStep k b) F H) :
    ∃ p : γ ≃ γ, Relation.ReflTransGen (SmallStep k b) F (rename p H) := by
  induction hs with
  | refl => exact ⟨Equiv.refl _, by
      simpa only [rename_id] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (SmallStep k b) F F)⟩
  | tail _ step ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := step
    have ht := smallStep_rename p hq
    rw [rename_comp] at ht
    exact ⟨q.trans p,hp.tail ht⟩

theorem unlabelled_of_rigid_component {k b : ℕ} {F H : Hyper γ}
    (hr : ∀ G, Relation.ReflTransGen (SmallStep k b) F G → G = F)
    (hn : ∀ p : γ ≃ γ, rename p H ≠ F) :
    ¬ Relation.ReflTransGen (UnlabelledStep k b) F H := by
  intro hs
  obtain ⟨p,hp⟩ := lift_unlabelled_path hs
  exact hn p (hr _ hp)
end Relabel

theorem padded_labelled_rigid (n u : ℕ) {G : Hyper (RegsHyperSwitchFamily.V n ⊕ Fin u)}
    (hp : Relation.ReflTransGen (SmallStep (3+u) n)
      (pad (RegsHyperSwitchFamily.Gred n)) G) :
    G = pad (RegsHyperSwitchFamily.Gred n) := by
  induction hp with
  | refl => rfl
  | tail _ step ih =>
    rw [ih] at step
    rcases padded_only_two_realizations n u _ step.1 step.2.1 with h | h
    · exact h
    · have hb := step.2.2
      rw [h, pad_difference, RegsHyperSwitchFamily.edge_change] at hb
      omega

#print axioms lift_unlabelled_path
#print axioms padded_labelled_rigid
end RegsHyperSwitchUniform

namespace RegsHyperSwitchUniform

open Finset
open RegsHyperSwitchFamily (Gred Gblue V)

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma strip_permuted_pad (p : α ⊕ β ≃ α ⊕ β)
    (hp : ∀ a : α, p (Sum.inl a) = Sum.inl a) (F : Hyper α) :
    strip ((pad F).image (fun e => e.map p.toEmbedding)) = F := by
  have h (e : Finset α) : stripEdge ((padEdge (β := β) e).map p.toEmbedding) = e := by
    ext a
    simp only [stripEdge, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w,hw,hwa⟩
      have hh : w = Sum.inl a := p.injective (hwa.trans (hp a).symm)
      exact (inl_mem_padEdge _ _).mp (hh ▸ hw)
    · intro ha
      exact ⟨Sum.inl a, (inl_mem_padEdge _ _).mpr ha, hp a⟩
  ext e
  simp only [strip, pad, mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨f,hf,rfl⟩,rfl⟩,he⟩
    rw [h] at he
    exact he ▸ hf
  · intro he
    exact ⟨_, ⟨padEdge e, ⟨e,he,rfl⟩,rfl⟩,h e⟩

lemma red_degree_lt_card (n : ℕ) (v : V n) :
    degree (Gred n) v < (Gred n).card := by
  change RegsHyperSwitchFamily.degree _ _ < _
  rw [RegsHyperSwitchFamily.Gred,
    RegsHyperSwitchFamily.degree_union RegsHyperSwitchFamily.red_pos_disj,
    RegsHyperSwitchFamily.red_degree,
    card_union_of_disjoint RegsHyperSwitchFamily.red_pos_disj,
    RegsHyperSwitchFamily.red_card]
  have hh : RegsHyperSwitchFamily.degree (RegsHyperSwitchFamily.pos n) v ≤
      (RegsHyperSwitchFamily.pos n).card := card_le_card (filter_subset _ _)
  omega

lemma padded_same_degree (n u : ℕ) (v : V n ⊕ Fin u) :
    degree (pad (Gred n)) v = degree (pad (Gblue n)) v := by
  have hd := RegsHyperSwitchFamily.red_blue_same_degree (n := n)
  cases v with
  | inl a => rw [pad_degree_left, pad_degree_left]; exact hd a
  | inr a =>
    rw [pad_degree_right, pad_degree_right]
    exact card_of_degrees (by decide : 0 < 3)
      (base_uniform RegsHyperSwitchFamily.red_valid) (base_uniform RegsHyperSwitchFamily.blue_valid) hd

lemma padded_degree_left_identifies (n u : ℕ) (a : V n) {w : V n ⊕ Fin u}
    (h : degree (pad (Gred n)) (Sum.inl a : V n ⊕ Fin u) = degree (pad (Gred n)) w) :
    w = Sum.inl a := by
  cases w with
  | inl b =>
    rw [pad_degree_left, pad_degree_left] at h
    exact congrArg Sum.inl (RegsHyperSwitchFamily.distinct_degrees h).symm
  | inr b =>
    rw [pad_degree_left, pad_degree_right] at h
    exact False.elim ((ne_of_lt (red_degree_lt_card n a)) h)


theorem padded_red_blue_not_isomorphic (n u : ℕ) (p : V n ⊕ Fin u ≃ V n ⊕ Fin u) :
    rename p (pad (β := Fin u) (Gred n)) ≠ pad (Gblue n) := by
  intro he
  have hfix (a : V n) : p (Sum.inl a) = Sum.inl a := by
    have hd := degree_rename p (pad (Gred n)) (p (Sum.inl a))
    rw [he, ← padded_same_degree, Equiv.symm_apply_apply] at hd
    exact padded_degree_left_identifies n u a hd.symm
  have hh := strip_permuted_pad p hfix (Gred n)
  have he' : (pad (Gred n)).image (fun e => e.map p.toEmbedding) = pad (Gblue n) := by
    rw [rename, Finset.map_eq_image] at he
    exact he
  rw [he', strip_pad_hyper] at hh
  have hex := RegsHyperSwitchFamily.edge_change (n := n)
  rw [hh, sdiff_self] at hex
  change 0 = n + 4 at hex
  omega

#print axioms padded_red_blue_not_isomorphic

end RegsHyperSwitchUniform

namespace RegsHyperSwitchUniform

/-- The padded obstruction survives passage to isomorphism classes. -/
theorem arbitrarily_large_unlabelled_switches (u b : ℕ) :
    let F := pad (β := Fin u) (RegsHyperSwitchFamily.Gred b)
    let H := pad (β := Fin u) (RegsHyperSwitchFamily.Gblue b)
    Uniform (3+u) F ∧ Uniform (3+u) H ∧
    (∀ v, degree F v = degree H v) ∧
    ¬ Relation.ReflTransGen (UnlabelledStep (3+u) b) F H := by
  have hlabel := arbitrarily_large_switches u b
  refine ⟨hlabel.1,hlabel.2.1,hlabel.2.2.1,?_⟩
  apply unlabelled_of_rigid_component (fun _ h => padded_labelled_rigid b u h)
  intro p hp
  have he := congrArg (rename p.symm) hp
  rw [rename_comp, Equiv.self_trans_symm, rename_id] at he
  exact padded_red_blue_not_isomorphic b u p.symm he.symm

theorem every_fixed_uniformity_unlabelled (k b : ℕ) (hk : 3 ≤ k) :
    ∃ F H : Hyper (RegsHyperSwitchFamily.V b ⊕ Fin (k-3)),
      Uniform k F ∧ Uniform k H ∧
      (∀ v, degree F v = degree H v) ∧
      (∀ p, rename p F ≠ H) ∧
      ¬ Relation.ReflTransGen (UnlabelledStep k b) F H := by
  have he : 3+(k-3) = k := by omega
  let F := pad (β := Fin (k-3)) (RegsHyperSwitchFamily.Gred b)
  let H := pad (β := Fin (k-3)) (RegsHyperSwitchFamily.Gblue b)
  have hn : ∀ p, rename p F ≠ H := padded_red_blue_not_isomorphic b (k-3)
  have h := arbitrarily_large_unlabelled_switches (k-3) b
  rw [he] at h
  exact ⟨F,H,h.1,h.2.1,h.2.2.1,hn,h.2.2.2⟩

#print axioms arbitrarily_large_unlabelled_switches
#print axioms every_fixed_uniformity_unlabelled
end RegsHyperSwitchUniform
