/- Adapted from YOUTH368, RegsHyperSwitchFamily.lean, for a family of cycles.
MIT License

Copyright (c) 2026 the contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

noncomputable section

namespace HyperCycles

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


structure Cycles where
  q : ℕ
  r : Fin q → ℕ

abbrev I (n : Cycles) := Σ j : Fin n.q, Fin (n.r j + 3)
def idx {n : Cycles} (i : I n) := (Fintype.equivFin (I n) i).val
lemma idx_lt {n : Cycles} (i : I n) : idx i < Fintype.card (I n) := Fin.isLt _
lemma idx_inj {n : Cycles} : Function.Injective (@idx n) := by
  intro a b h
  exact (Fintype.equivFin (I n)).injective (Fin.ext h)

def succ {n : Cycles} (i : I n) : I n := ⟨i.1,i.2+1⟩
def prev {n : Cycles} (i : I n) : I n := ⟨i.1,i.2-1⟩
@[simp] lemma succ_prev {n : Cycles} (i : I n) : succ (prev i) = i := by
  rcases i with ⟨j,a⟩
  exact congrArg (fun t => (⟨j,t⟩ : I n)) (sub_add_cancel a 1)
@[simp] lemma prev_succ {n : Cycles} (i : I n) : prev (succ i) = i := by
  rcases i with ⟨j,a⟩
  exact congrArg (fun t => (⟨j,t⟩ : I n)) (add_sub_cancel_right a 1)
lemma succ_inj {n : Cycles} : Function.Injective (@succ n) :=
  Function.LeftInverse.injective prev_succ

lemma not_fixed {n : Cycles} (i : I n) : i ≠ succ i := by
  rcases i with ⟨j,a⟩
  intro h
  have he : a = a+1 := eq_of_heq (Sigma.mk.inj h).2
  have hh : (1 : Fin (n.r j+3)) = 0 := add_left_cancel (he.symm.trans (add_zero a).symm)
  have hv := congrArg Fin.val hh
  change 1 % (n.r j+3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n.r j+3)] at hv
  omega

private lemma next_reverse {n : Cycles} {i j : I n} (h : i = succ j) (h' : succ i = j) : False := by
  subst i
  rcases j with ⟨j,a⟩
  have he : a+1+1 = a := eq_of_heq (Sigma.mk.inj h').2
  have hz : (1+1 : Fin (n.r j+3)) = 0 :=
    add_left_cancel (((add_assoc a 1 1).symm.trans he).trans (add_zero a).symm)
  have hv := congrArg Fin.val hz
  rw [Fin.val_add] at hv
  change ((1 % (n.r j+3) + 1 % (n.r j+3)) % (n.r j+3)) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n.r j+3), Nat.mod_eq_of_lt (by omega : 1+1 < n.r j+3)] at hv
  omega

abbrev V (n : Cycles) := Fin 3 × I n
abbrev Edge (n : Cycles) := Finset (V n)
abbrev HG (n : Cycles) := Finset (Edge n)

def A {n : Cycles} (i : I n) : V n := (0,i)
def B {n : Cycles} (i : I n) : V n := (1,i)
def C {n : Cycles} (i : I n) : V n := (2,i)

def triple {n : Cycles} (a b c : V n) : Edge n := {a,b,c}

def R {n : Cycles} (i : I n) : Edge n := triple (A i) (B i) (C (succ i))
def S {n : Cycles} (i : I n) : Edge n := triple (A i) (B (succ i)) (C i)

def offset (r : Fin 3) : ℤ := [1,3,-4][r.val]!

def M (n : Cycles) : ℤ := 7 * y (Fintype.card (I n))

def remW {n : Cycles} (v : V n) : ℤ :=
  if v.1 = 0 then -y (idx v.2) - y (idx (succ v.2)) else y (idx v.2)

def w {n : Cycles} (v : V n) : ℤ := offset v.1 * M n + remW v

lemma rem_bounds {n : Cycles} (v : V n) : -2 * y (Fintype.card (I n)) ≤ remW v ∧ remW v ≤ 2 * y (Fintype.card (I n)) := by
  have h₁ : y (idx v.2) ≤ y (Fintype.card (I n)) := y_strict.monotone (Nat.le_of_lt (idx_lt v.2))
  have h₂ : y (idx (succ v.2)) ≤ y (Fintype.card (I n)) := y_strict.monotone (Nat.le_of_lt (idx_lt (succ v.2)))
  have hp := y_pos (Fintype.card (I n))
  have hp₁ := y_pos (idx v.2)
  have hp₂ := y_pos (idx (succ v.2))
  unfold remW
  split <;> constructor <;> linarith

lemma offset_zero : ∀ i j k : Fin 3, offset i + offset j + offset k = 0 ↔
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide +kernel

lemma distinct_colors {n : Cycles} {a b c : V n}
    (h : w a + w b + w c = 0) : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  apply (offset_zero a.1 b.1 c.1).mp
  have ha := rem_bounds a
  have hb := rem_bounds b
  have hc := rem_bounds c
  have hd : 0 < y (Fintype.card (I n)) := y_pos _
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


lemma mixed_weight {n : Cycles} (i j k : I n) :
    w (A i) + w (B j) + w (C k) = y (idx j) + y (idx k) - (y (idx i) + y (idx (succ i))) := by
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [w, offset, remW, A, B, C, h₂]
  ring

lemma reorder {n : Cycles} (a b c : V n)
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

def edgeWeight {n : Cycles} (e : Edge n) : ℤ := ∑ v ∈ e, w v

lemma edgeWeight_triple {n : Cycles} {a b c : V n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : edgeWeight (triple a b c) = w a + w b + w c := by
  simp [edgeWeight, triple, hab, hac, hbc, Finset.sum_insert, add_assoc]

lemma zero_classification {n : Cycles} {e : Edge n} (hcard : e.card = 3) (he : edgeWeight e = 0) :
    (∃ i : I n, e = R i) ∨ (∃ i : I n, e = S i) := by
  obtain ⟨a,b,c,hab,hac,hbc,hr⟩ := Finset.card_eq_three.mp hcard
  change e = triple a b c at hr
  have hh := he
  rw [hr, edgeWeight_triple hab hac hbc] at hh
  obtain ⟨h₁,h₂,h₃⟩ := distinct_colors hh
  obtain ⟨i,j,k,htr⟩ := reorder a b c h₁ h₂ h₃
  rw [hr, htr, edgeWeight_triple (by simp [A,B]) (by simp [A,C]) (by simp [B,C]),
    mixed_weight] at he
  have h : y (idx j) + y (idx k) = y (idx i) + y (idx (succ i)) := by linarith
  rcases sidon h with ⟨hj,hk⟩ | ⟨hj,hk⟩
  · left
    exact ⟨i, by rw [hr, htr, idx_inj hj, idx_inj hk]; rfl⟩
  · right
    exact ⟨i, by rw [hr, htr, idx_inj hj, idx_inj hk]; rfl⟩

variable {n : Cycles}

@[simp] lemma A_mem_R (i j : I n) : A i ∈ R j ↔ i = j := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma B_mem_R (i j : I n) : B i ∈ R j ↔ i = j := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma C_mem_R (i j : I n) : C i ∈ R j ↔ i = succ j := by
  simp [R, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma A_mem_S (i j : I n) : A i ∈ S j ↔ i = j := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma B_mem_S (i j : I n) : B i ∈ S j ↔ i = succ j := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

@[simp] lemma C_mem_S (i j : I n) : C i ∈ S j ↔ i = j := by
  simp [S, triple, A, B, C, Finset.mem_insert, Finset.mem_singleton]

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

def red (n : Cycles) : HG n := Finset.univ.image R

def blue (n : Cycles) : HG n := Finset.univ.image S

def zero (n : Cycles) : HG n := red n ∪ blue n

lemma R_card (i : I n) : (R i).card = 3 := by
  apply Finset.card_eq_three.mpr
  exact ⟨A i, B i, C (succ i), by simp [A,B], by simp [A,C], by simp [B,C], rfl⟩

lemma S_card (i : I n) : (S i).card = 3 := by
  apply Finset.card_eq_three.mpr
  exact ⟨A i, B (succ i), C i, by simp [A,B], by simp [A,C], by simp [B,C], rfl⟩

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


def degree {n : Cycles} (H : HG n) (v : V n) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

def picked {n : Cycles} (D : HG n) (e : Edge n) : ℕ := if e ∈ D then 1 else 0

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

lemma links_B (i : I n) : (zero n).filter (fun e => B (succ i) ∈ e) = {R (succ i),S i} := by
  ext e
  simp only [Finset.mem_filter, zero_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩,hm⟩
    · exact Or.inl (congrArg R ((B_mem_R (succ i) j).mp hm).symm)
    · have h : i = j := succ_inj ((B_mem_S _ _).mp hm)
      exact Or.inr (congrArg S h.symm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨_,rfl⟩, (B_mem_R _ _).mpr rfl⟩
    · exact ⟨Or.inr ⟨i,rfl⟩, (B_mem_S _ _).mpr rfl⟩

lemma degree_eq_pair {D : HG n} (hD : D ⊆ zero n) (v : V n)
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

lemma cyclic_constant {α : Type*} (f : I n → α) (h : ∀ i, f (succ i) = f i) (i : I n) :
    f i = f ⟨i.1,0⟩ := by
  rcases i with ⟨j,u⟩
  change f ⟨j,u⟩ = f ⟨j,0⟩
  induction u using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hh : (i.succ : Fin (n.r j+3)) = i.castSucc + 1 := by
      apply Fin.ext
      rw [Fin.val_add]
      change i.val+1 = (i.val+1%(n.r j+3)) % (n.r j+3)
      have hi := i.isLt
      rw [Nat.mod_eq_of_lt (by omega : 1 < n.r j+3), Nat.mod_eq_of_lt (by omega : i.val+1<n.r j+3)]
    rw [hh]
    exact (h ⟨j,i.castSucc⟩).trans ih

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

lemma index_eq (i j : I n) : i = succ j ↔ j = prev i := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

lemma red_degree (v : V n) : degree (red n) v = 1 := by
  rcases v with ⟨c,i⟩
  fin_cases c
  · exact degree_image_single R (A i) i (fun j => (A_mem_R i j).trans eq_comm)
  · exact degree_image_single R (B i) i (fun j => (B_mem_R i j).trans eq_comm)
  · exact degree_image_single R (C i) (prev i) (fun j => (C_mem_R i j).trans (index_eq i j))

lemma blue_degree (v : V n) : degree (blue n) v = 1 := by
  rcases v with ⟨c,i⟩
  fin_cases c
  · exact degree_image_single S (A i) i (fun j => (A_mem_S i j).trans eq_comm)
  · exact degree_image_single S (B i) (prev i) (fun j => (B_mem_S i j).trans (index_eq i j))
  · exact degree_image_single S (C i) i (fun j => (C_mem_S i j).trans eq_comm)

def allEdges (n : Cycles) : HG n := (Finset.univ : Finset (V n)).powersetCard 3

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

def pos (n : Cycles) : HG n := (allEdges n).filter (fun e => 0 < edgeWeight e)

def Gred (n : Cycles) : HG n := pos n ∪ red n
def Gblue (n : Cycles) : HG n := pos n ∪ blue n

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

private lemma weight_inj : Function.Injective (@w n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hc : offset a = offset b := by
    have hi := rem_bounds (a,i)
    have hj := rem_bounds (b,j)
    have hp := y_pos (Fintype.card (I n))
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
  · have he : y (idx i) + y (idx (succ i)) = y (idx j) + y (idx (succ j)) := by
      simp [remW, ha] at hm
      linarith
    rcases sidon he with h | h
    · exact idx_inj h.1
    · exact (next_reverse (idx_inj h.1) (idx_inj h.2)).elim
  · exact idx_inj (y_strict.injective (by simpa [remW, ha] using hm))

private lemma red_blue_pair {u v : V n} {i j : I n} (hn : u ≠ v)
    (huR : u ∈ R i) (hvR : v ∈ R i) (huS : u ∈ S j) (hvS : v ∈ S j) : False := by
  simp only [R,triple,mem_insert,mem_singleton] at huR hvR
  rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
  all_goals first
    | exact hn rfl
    | simp only [A_mem_S, B_mem_S, C_mem_S] at huS hvS
      first
      | exact next_reverse huS hvS
      | exact next_reverse hvS huS
      | subst j; exact not_fixed _ (by first | assumption | symm; assumption)
end HyperCycles

namespace HyperCycles
open Finset
variable {n : Cycles}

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
end HyperCycles

