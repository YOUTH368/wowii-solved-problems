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
import HyperConsequences
noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}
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

lemma weight_inj_full : Function.Injective (@w n) := by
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

lemma unique_at {H : HG n} {u : V n} (h : degree H u = 1)
    {e f : Edge n} (he : e ∈ H) (hf : f ∈ H) (hu : u ∈ e) (hu' : u ∈ f) : e = f := by
  obtain ⟨a,ha⟩ := card_eq_one.mp h
  have h1 : e ∈ H.filter (fun t => u ∈ t) := mem_filter.mpr ⟨he,hu⟩
  have h2 : f ∈ H.filter (fun t => u ∈ t) := mem_filter.mpr ⟨hf,hu'⟩
  rw [ha,mem_singleton] at h1 h2
  exact h1.trans h2.symm

theorem zero_linear {e f : Edge n} (he : e ∈ zero n) (hf : f ∈ zero n)
    {u v : V n} (hu : u ∈ e) (hv : v ∈ e) (hu' : u ∈ f) (hv' : v ∈ f) (hne : u ≠ v) :
    e = f := by
  rcases mem_union.mp he with hr | hb <;> rcases mem_union.mp hf with hr' | hb'
  · exact unique_at (red_degree u) hr hr' hu hu'
  · obtain ⟨i,rfl⟩ := red_mem.mp hr
    obtain ⟨j,rfl⟩ := blue_mem.mp hb'
    exact (red_blue_pair hne hu hv hu' hv').elim
  · obtain ⟨i,rfl⟩ := red_mem.mp hr'
    obtain ⟨j,rfl⟩ := blue_mem.mp hb
    exact (red_blue_pair hne hu' hv' hu hv).elim
  · exact unique_at (blue_degree u) hb hb' hu hu'

def weights (L : ℤ) (v : V n) := offset v.1 * L + remW v
def large (n : Cycles) (L : ℤ) := ∀ i : I n, 6 * y (idx i) < L
lemma largeM (n : Cycles) : large n (M n) := by
  intro i
  unfold M
  linarith [y_strict (idx_lt i),y_pos (idx i)]
lemma residue_bound {L} (hl : large n L) (v : V n) :
    -L < 3 * remW v ∧ 3 * remW v < L := by
  have h := hl v.2
  have h' := hl (succ v.2)
  have hp := y_pos (idx v.2)
  have hp' := y_pos (idx (succ v.2))
  unfold remW
  split <;> constructor <;> linarith

lemma sign_test {a b L : ℤ} (h1 : -L < b) (h2 : b < L) :
    0 < a * L + b ↔ 0 < a ∨ (a = 0 ∧ 0 < b) := by
  rcases lt_trichotomy a 0 with h|h|h
  · have hm := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ L by omega)
    rw [neg_one_mul] at hm
    omega
  · simp [h]
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ L by omega)
    rw [one_mul] at hm
    omega

lemma weight_order_aux {L} (hl : large n L) (a b : V n) :
    weights L a < weights L b ↔
      0 < offset b.1 - offset a.1 ∨ (offset b.1 - offset a.1 = 0 ∧ 0 < remW b - remW a) := by
  have ha := residue_bound hl a
  have hb := residue_bound hl b
  rw [← sub_pos,show weights L b - weights L a =
    (offset b.1 - offset a.1)*L + (remW b - remW a) by unfold weights; ring]
  exact sign_test (by omega) (by omega)

theorem arbitrary_order {L} (hl : large n L) (a b : V n) :
    weights L a < weights L b ↔ w a < w b :=
  (weight_order_aux hl a b).trans (weight_order_aux (largeM n) a b).symm

theorem arbitrary_inj {L} (hl : large n L) : Function.Injective (weights (n := n) L) := by
  intro a b h
  apply weight_inj_full
  exact le_antisymm (not_lt.mp fun t => (arbitrary_order hl _ _ |>.mpr t).ne h.symm)
    (not_lt.mp fun t => (arbitrary_order hl _ _ |>.mpr t).ne h)

lemma triple_test {L} (hl : large n L) (a b c : V n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    0 < s*(weights L a + weights L b + weights L c) ↔
      0 < s*(offset a.1+offset b.1+offset c.1) ∨
      (s*(offset a.1+offset b.1+offset c.1)=0 ∧ 0 < s*(remW a+remW b+remW c)) := by
  have ha := residue_bound hl a
  have hb := residue_bound hl b
  have hc := residue_bound hl c
  rw [show s*(weights L a + weights L b + weights L c) =
    s*(offset a.1+offset b.1+offset c.1)*L + s*(remW a+remW b+remW c) by unfold weights; ring]
  apply sign_test <;> rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega

theorem arbitrary_sign {L} (hl : large n L) (e : Edge n) (h : e.card = 3) :
    (0 < ∑ a ∈ e, weights L a ↔ 0 < edgeWeight e) ∧
    ((∑ a ∈ e, weights L a) = 0 ↔ edgeWeight e = 0) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp h
  have hp := (triple_test hl a b c 1 (.inl rfl)).trans
    (triple_test (largeM n) a b c 1 (.inl rfl)).symm
  have hn := (triple_test hl a b c (-1) (.inr rfl)).trans
    (triple_test (largeM n) a b c (-1) (.inr rfl)).symm
  simp only [weights,one_mul,neg_one_mul] at hp hn
  simp [edgeWeight,w,weights,hab,hac,hbc,Finset.sum_insert]
  omega

theorem matching_bijection (n : Cycles) :
    Function.Bijective (fun x : Bits n =>
      (⟨matching x,matching_sub x,matching_degree x⟩ : {D : HG n // D ⊆ zero n ∧ ∀ v, degree D v = 1})) := by
  constructor
  · intro x z h
    have he : matching x = matching z := congrArg Subtype.val h
    apply graph_inj
    rw [graph,graph,he]
  · rintro ⟨D,hD,hd⟩
    obtain ⟨x,rfl⟩ := classify_zero D hD hd
    exact ⟨x,rfl⟩
end HyperCycles
