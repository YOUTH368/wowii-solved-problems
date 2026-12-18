/-
SPDX-License-Identifier: MIT
Companion to YOUTH368, REGSCaterpillarTwins.lean (commit 0d6b8b91b09f56895334922b3291e06530b723c3).
The private interval reindexing and disjointness routines are adapted
from that file. This extension does not change the predicates in the source.
-/
import REGSCaterpillarTwins
open scoped BigOperators
open SimpleGraph
namespace CaterpillarTwins.Refined

private theorem edgeRanges_disjoint {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : Copy H G} (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (fun e : H.edgeSet => e.val.map f))
      (Set.range (fun e : H.edgeSet => e.val.map g)) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨⟨ef,hef⟩,hf⟩ ⟨⟨eg,heg⟩,hg⟩
  change ef.map f = e at hf
  change eg.map g = e at hg
  clear hef heg
  revert hf hg
  induction ef, eg using Sym2.inductionOn₂
  rename_i a b c d
  intro hf hg
  have he : s(f a,f b) = s(g c,g d) := hf.trans hg.symm
  rcases Sym2.eq_iff.mp he with H | H
  · exact Set.disjoint_left.mp h ⟨a,rfl⟩ ⟨c,H.1.symm⟩
  · exact Set.disjoint_left.mp h ⟨a,rfl⟩ ⟨d,H.1.symm⟩

private theorem reflected_with_spine {s r a b : ℕ} (w : Fin s → ℕ)
    (hl : a+r ≤ s) (hb : b < s) (hr : r ≤ b+1)
    (hdisj : a+2*r ≤ b+1) (hpos : 0 < r) :
    hasTwins (cat w) ((∑ i, reflects w hl hb hr i) + r - 1) := by
  classical
  let u := reflects w hl hb hr
  let f : cat u ↪g cat w :=
    CatEmbedding (leftIdx a hl) (fun i => min_le_left ..) (left_spineAdj a hl)
  let g : cat u ↪g cat w :=
    CatEmbedding (rightIdx b hb hr) (fun i => min_le_right ..) (right_spineAdj b hb hr)
  have hsize : (∑ i, u i) + r - 1 ≤ Nat.card (cat u).edgeSet := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    have h := (cat_isTree u hpos).card_edgeFinset
    rw [cat_order] at h
    omega
  refine ⟨Vert u, inferInstance, cat u, f.toCopy, g.toCopy, cat_connected u hpos, hsize, edgeRanges_disjoint ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have he := congrArg (fun z : Vert w => base z) hy
  have hx := (base x).isLt
  have hy' := (base y).isLt
  change base (g y) = base (f x) at he
  have hR : base (g y) = rightIdx b hb hr (base y) :=
    base_lift (w := w) (u := u) (rightIdx b hb hr) (fun _ => min_le_right ..) y
  have hL : base (f x) = leftIdx a hl (base x) :=
    base_lift (w := w) (u := u) (leftIdx a hl) (fun _ => min_le_left ..) x
  rw [hR, hL] at he
  have hn := congrArg Fin.val he
  change b - (base y).val = a + (base x).val at hn
  omega

private theorem reflect_card_formula {s q : ℕ} (w : Fin s → ℕ)
    (hq : q < 2*s) :
    let a := q+1-s
    let r := (q+1)/2-a
    let b := q-a
    ∃ (hl : a+r ≤ s) (hb : b < s) (hr : r ≤ b+1),
      a+2*r ≤ b+1 ∧ (∑ i, reflects w hl hb hr i) = halfLoadAt w q := by
  classical
  dsimp only
  let a := q+1-s
  let r := (q+1)/2-a
  let b := q-a
  have haq : a ≤ q := by dsimp [a]; omega
  have har : a + r = (q+1)/2 := by dsimp [a, r]; omega
  have hl : a+r ≤ s := by omega
  have hb : b < s := by dsimp [a,b]; omega
  have hr : r ≤ b+1 := by dsimp [b]; omega
  have hdisj : a + 2*r ≤ b+1 := by dsimp [b]; omega
  refine ⟨hl,hb,hr,hdisj,?_⟩
  unfold halfLoadAt
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (leftIdx a hl i, rightIdx b hb hr i)) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change a+i.val < b-i.val ∧ a+i.val + (b-i.val) = q
    dsimp [b] at *
    omega
  · intro i _ j _ he
    exact (leftIdx a hl).injective (congrArg Prod.fst he)
  · rintro ⟨i,j⟩ hp
    have hi := i.isLt
    have hj := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hai : a ≤ i.val := by dsimp [a]; omega
    have hu : i.val-a < r := by dsimp [r]; omega
    refine ⟨⟨i.val-a,hu⟩,Finset.mem_univ _,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change a + (i.val-a) = i.val
      omega
    · change b - (i.val-a) = j.val
      dsimp [b]
      omega
  · intros
    rfl

/-- A leaf weight of one at every position counts one vertex per
reflecting pair in addition to its leaf contribution. -/
theorem reflection_plus_one {s M : ℕ} (w : Fin s → ℕ)
    (h : ¬ hasTwins (cat w) (M+1)) {q : ℕ} (hq : q < 2*s) :
    halfLoadAt (fun i => w i + 1) q ≤ M + 1 := by
  classical
  obtain ⟨hl,hb,hr,hdisj,hcard⟩ := reflect_card_formula w hq
  obtain ⟨hl',hb',hr',_,hcard'⟩ := reflect_card_formula (fun i => w i+1) hq
  let r := (q+1)/2 - (q+1-s)
  have hsum : (∑ i, reflects (fun j => w j+1) hl' hb' hr' i) =
      (∑ i, reflects w hl hb hr i) + r := by
    have hp (i : Fin r) : reflects (fun j => w j+1) hl' hb' hr' i =
        reflects w hl hb hr i + 1 := by
      change min (w (leftIdx _ hl i) + 1) (w (rightIdx _ hb hr i) + 1) =
          min (w (leftIdx _ hl i)) (w (rightIdx _ hb hr i)) + 1
      omega
    simp only [hp, Finset.sum_add_distrib]
    simp [r]
  rw [← hcard', hsum]
  by_cases hp : 0 < r
  · have ht := reflected_with_spine w hl hb hr hdisj hp
    by_contra hn
    exact h (hasTwins_mono ht (by unfold r at *; omega))
  · have he : IsEmpty (Fin r) := by
      rw [show r = 0 by omega]
      infer_instance
    change (∑ i : Fin r, reflects w hl hb hr i) + r ≤ M+1
    rw [Finset.sum_of_isEmpty]
    omega

theorem half_mono {s : ℕ} {u w : Fin s → ℕ}
    (hu : ∀ i, u i ≤ w i) (q : ℕ) : halfLoadAt u q ≤ halfLoadAt w q := by
  unfold halfLoadAt
  apply Finset.sum_le_sum
  intro p _
  split
  · exact min_le_min (hu _) (hu _)
  · exact le_rfl

theorem bound_at {s M : ℕ} (w : Fin s → ℕ)
    (h : ¬ hasTwins (cat w) (M+1)) (q : ℕ) : halfLoadAt w q ≤ M := by
  by_cases h0 : 0 < halfLoadAt w q
  · by_contra hgt
    exact h (hasTwins_mono (reflected_load_twins w h0) (by omega))
  · omega

private theorem sum_diag {s : ℕ} (u : Fin s → ℕ) :
    (∑ q ∈ Finset.range (2*s), diagonalLoadAt u q) = ∑ i, u i := by
  unfold diagonalLoadAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.mem_range, show 2*i.val < 2*s by omega]

private theorem truncate_load {s M : ℕ} (u w : Fin s → ℕ)
    (h : ¬ hasTwins (cat w) (M+1)) (hu : ∀ i, u i ≤ w i)
    (hs : 0 < s) (hs' : s ≤ 2*M+2) :
    (∑ p : Fin s × Fin s, min (u p.1) (u p.2)) ≤
        (∑ i, u i) + 4*(M+1)^2 := by
  let v (i : Fin s) := u i + 1
  have hq : ∀ q ∈ Finset.range (2*s-1), halfLoadAt v q ≤ M+1 := by
    intro q hq
    have hl := Finset.mem_range.mp hq
    exact (half_mono (w := fun i => w i + 1)
      (u := v) (fun i => Nat.add_le_add_right (hu i) 1) q).trans
      (reflection_plus_one w h (by omega))
  have hlast : halfLoadAt v (2*s-1) = 0 := by
    unfold halfLoadAt
    apply Finset.sum_eq_zero
    intro p _
    have hn : p.1.val+p.2.val ≠ 2*s-1 := by omega
    simp [hn]
  have hsum : (∑ q ∈ Finset.range (2*s), halfLoadAt v q) ≤ (2*s-1)*(M+1) := by
    have hhalf := Finset.sum_le_sum hq
    have he : 2*s = (2*s-1)+1 := by omega
    conv_lhs => rw [he, Finset.sum_range_succ, hlast, add_zero]
    simpa using hhalf
  have hid := sum_load_eq v
  simp only [load_decomposition, Finset.sum_add_distrib, ← Finset.mul_sum, sum_diag] at hid
  have hp (p : Fin s × Fin s) : min (v p.1) (v p.2) = min (u p.1) (u p.2) + 1 := by
    unfold v
    omega
  simp only [hp, Finset.sum_add_distrib] at hid
  have hv : (∑ i, v i) = (∑ i, u i) + s := by simp [v,Finset.sum_add_distrib]
  have hc : (∑ _p : Fin s × Fin s, (1 : ℕ)) = s*s := by simp
  rw [hv,hc] at hid
  have hcomp : 2*s-1+1=2*s := by omega
  have hp' : (2*(M+1)-s)*(2*(M+1)-s+1) ≥ 0 := Nat.zero_le _
  have he : 2*(M+1)-s+s=2*(M+1) := by omega
  have hbase : 2*((2*s-1)*(M+1)) + s ≤ s*s + 4*(M+1)^2 := by
    nlinarith [congrArg (fun x : ℕ => x*(M+1)) hcomp,
      congrArg (fun x : ℕ => x*x) he, congrArg (fun x : ℕ => x*s) he,
      congrArg (fun x : ℕ => x*(M+1)) he]
  omega

theorem strong_lower_bound {s M : ℕ} (w : Fin s → ℕ) (hs : 0<s)
    (h : ¬ hasTwins (cat w) (M+1)) :
    ((s + ∑ i, w i) - (5*M+3))^2 ≤ 4*M*(M+1)^2 := by
  classical
  have hmax (k : ℕ) (hk : hasTwins (cat w) k) : k ≤ M :=
    Nat.le_of_not_gt fun hgt => h (hasTwins_mono hk hgt)
  have hsp := hmax _ (spine_twins w hs)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w
    ⟨⟨0,hs⟩,Finset.mem_univ _⟩
  let u (i : Fin s) := if i = a then 0 else w i
  have hle (i) : u i ≤ w i := by unfold u; split <;> omega
  have hsmall (i) : u i ≤ M := by
    unfold u
    split
    · omega
    next hn =>
      have hai := ha i (Finset.mem_univ _)
      have haux (x y : Fin s) (hxy : x.val < y.val) :
          min (w x) (w y) ≤ M := by
        refine le_trans ?_ (bound_at w h (x.val+y.val))
        unfold halfLoadAt
        have hh := Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin s × Fin s)))
          (f := fun p : Fin s × Fin s => if (p.1 : ℕ) < p.2 ∧
            (p.1 : ℕ) + p.2 = x.val+y.val then min (w p.1) (w p.2) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (x,y))
        simpa [hxy] using hh
      rcases lt_or_gt_of_ne hn with h1|h1
      · simpa [min_eq_left hai] using haux i a h1
      · simpa [min_eq_right hai] using haux a i h1
  have hw : (∑ i, w i) = (∑ i, u i) + w a := by
    have hp (i : Fin s) : w i = u i + if i=a then w a else 0 := by
      by_cases ha' : i = a <;> simp [u,ha']
    calc
      _ = ∑ i, (u i + if i=a then w a else 0) :=
        Finset.sum_congr rfl fun i _ => hp i
      _ = _ := by simp [Finset.sum_add_distrib]
  have hp (p : Fin s × Fin s) : u p.1 * u p.2 ≤ M * min (u p.1) (u p.2) := by
    rcases le_total (u p.1) (u p.2) with h' | h'
    · rw [min_eq_left h', mul_comm (u p.1)]
      exact Nat.mul_le_mul_right _ (hsmall p.2)
    · rw [min_eq_right h']
      exact Nat.mul_le_mul_right _ (hsmall p.1)
  let W := ∑ i, u i
  have hW : W^2 ≤ M*(W+4*(M+1)^2) := by
    calc
      W^2 = ∑ p : Fin s × Fin s, u p.1 * u p.2 := by
        unfold W
        rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ ≤ ∑ p : Fin s × Fin s, M * min (u p.1) (u p.2) :=
        Finset.sum_le_sum fun p _ => hp p
      _ = M * ∑ p : Fin s × Fin s, min (u p.1) (u p.2) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (truncate_load u w h hle hs (by omega))
  have hd := hmax _ (star_twins w a)
  have hN : (s + ∑ i, w i) - (5*M+3) ≤ W-M := by unfold W; omega
  refine (Nat.pow_le_pow_left hN 2).trans ?_
  by_cases h' : M ≤ W
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h'
    rw [ht,Nat.add_sub_cancel_left]
    rw [ht] at hW
    nlinarith [Nat.zero_le (M*t)]
  · rw [Nat.sub_eq_zero_of_le (by omega : W ≤ M)]
    simp

#print axioms strong_lower_bound
end CaterpillarTwins.Refined

