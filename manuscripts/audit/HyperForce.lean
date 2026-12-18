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
import HyperPadding
noncomputable section
namespace HyperForce
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev HG (α : Type) := Finset (Finset α)
def degree (F : HG α) (v : α) := (F.filter (v ∈ ·)).card
variable (w : α → ℝ) (E : HG α)
def edgeWeight (e : Finset α) := ∑ v ∈ e, w v
def pos := E.filter (fun e => 0 < edgeWeight w e)
def zero := E.filter (fun e => edgeWeight w e = 0)
def total (H : HG α) := ∑ e ∈ H, edgeWeight w e
theorem total_eq_weighted_degree (H : HG α) :
    total w H = ∑ v : α, (degree H v : ℝ) * w v := by
  unfold total edgeWeight degree
  calc
    _ = ∑ e ∈ H, ∑ v : α, if v ∈ e then w v else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v : α, ∑ e ∈ H, if v ∈ e then w v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp

omit [Fintype α] in
lemma degree_union {F H : HG α} (h : Disjoint F H) (v : α) :
    degree (F ∪ H) v = degree F v + degree H v := by
  simp only [degree, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr (fun _ he hf =>
    (Finset.disjoint_left.mp h) (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1)


omit [Fintype α] [DecidableEq α] in
lemma sep {D : HG α} (hd : D ⊆ zero w E) : Disjoint (pos w E) D := by
  apply disjoint_left.mpr
  intro e he hf
  exact (ne_of_gt (mem_filter.mp he).2) (mem_filter.mp (hd hf)).2

theorem forcing (M H : HG α) (hm : M ⊆ zero w E) (hdm : ∀ v, degree M v = 1) :
    (H ⊆ E ∧ ∀ v, degree H v = degree (pos w E) v + 1) ↔
    ∃ D : HG α, D ⊆ zero w E ∧ (∀ v, degree D v = 1) ∧ H = pos w E ∪ D := by
  constructor
  · rintro ⟨hv,hd⟩
    have htotal : total w H = total w (pos w E) := by
      calc
        _ = total w (pos w E ∪ M) := by
          simp only [total_eq_weighted_degree,degree_union (sep w E hm),hd,hdm]
        _ = _ := by
          unfold total
          rw [sum_union (sep w E hm),sum_eq_zero (s := M) (fun e he => (mem_filter.mp (hm he)).2),add_zero]
    let C := H ∩ (pos w E)
    have hp := Finset.sum_sdiff (Finset.inter_subset_right : C ⊆ (pos w E)) (f := (edgeWeight w))
    have hh := Finset.sum_sdiff (Finset.inter_subset_left : C ⊆ H) (f := (edgeWeight w))
    have hpe : ∀ e ∈ (pos w E) \ C, 0 < (edgeWeight w) e := by
      intro e he
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hhe : ∀ e ∈ H \ C, (edgeWeight w) e ≤ 0 := by
      intro e he
      have heH := (Finset.mem_sdiff.mp he).1
      have hn := (Finset.mem_sdiff.mp he).2
      by_contra! h
      exact hn (Finset.mem_inter.mpr ⟨heH, Finset.mem_filter.mpr ⟨hv heH,h⟩⟩)
    have hnp := Finset.sum_nonneg (fun e he => (hpe e he).le)
    have hnh := Finset.sum_nonpos hhe
    simp only [total] at htotal
    have hsp : (∑ e ∈ (pos w E) \ C, (edgeWeight w) e) = 0 := by linarith
    have hsh : (∑ e ∈ H \ C, (edgeWeight w) e) = 0 := by linarith
    have Hsub : (pos w E) ⊆ H := by
      intro e he
      by_contra hn
      have hMem : e ∈ (pos w E) \ C := Finset.mem_sdiff.mpr ⟨he, fun ht =>
        hn (Finset.mem_inter.mp ht).1⟩
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => (hpe a ha).le)).mp hsp e hMem
      exact (ne_of_gt (hpe e hMem)) hz
    have hn : ∀ e ∈ H, 0 ≤ (edgeWeight w) e := by
      intro e he
      by_contra! h
      have hMem : e ∈ H \ C := Finset.mem_sdiff.mpr ⟨he, fun ht =>
        (not_lt_of_ge h.le) (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2⟩
      have hneg := (Finset.sum_neg_distrib (s := H \ C) (f := (edgeWeight w)))
      rw [hsh, neg_zero] at hneg
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (f := fun a => -(edgeWeight w) a)
        (fun a ha => neg_nonneg.mpr (hhe a ha))).mp hneg e hMem
      linarith
    
    let D := H \ pos w E
    have hd0 : D ⊆ zero w E := by
      intro e he
      obtain ⟨he',hne⟩ := mem_sdiff.mp he
      exact mem_filter.mpr ⟨hv he',le_antisymm
        (le_of_not_gt fun h => hne (mem_filter.mpr ⟨hv he',h⟩)) (hn e he')⟩
    have heq : H = pos w E ∪ D := by rw [union_comm]; exact (sdiff_union_of_subset Hsub).symm
    refine ⟨D,hd0,?_,heq⟩
    intro v
    have h := hd v
    rw [heq,degree_union (sep w E hd0)] at h
    omega
  · rintro ⟨D,hD,hd,rfl⟩
    exact ⟨union_subset (filter_subset _ _) (hD.trans (filter_subset _ _)),
      fun v => by rw [degree_union (sep w E hD),hd]⟩
end HyperForce
