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
