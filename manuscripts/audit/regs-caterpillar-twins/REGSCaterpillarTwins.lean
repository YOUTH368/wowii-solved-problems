/-
SPDX-License-Identifier: MIT
REGS 2012 Problem 5: edge-disjoint connected twins in caterpillars.
See the accompanying proof note for the problem statement, prior bounds, and citations.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Bertrand

namespace CaterpillarTwins
open scoped BigOperators

def halfLoadAt {s : ℕ} (w : Fin s → ℕ) (q : ℕ) : ℕ :=
  ∑ p : Fin s × Fin s,
    if (p.1 : ℕ) < p.2 ∧ (p.1 : ℕ) + p.2 = q then min (w p.1) (w p.2) else 0


open SimpleGraph

abbrev Vert {s : ℕ} (w : Fin s → ℕ) := Fin s ⊕ (Σ i : Fin s, Fin (w i))

def diagonalLoadAt {s : ℕ} (w : Fin s → ℕ) (q : ℕ) : ℕ :=
  ∑ i : Fin s, if 2 * (i : ℕ) = q then w i else 0

def loadAt {s : ℕ} (w : Fin s → ℕ) (q : ℕ) : ℕ :=
  ∑ p : Fin s × Fin s, if (p.1 : ℕ) + p.2 = q then min (w p.1) (w p.2) else 0

theorem load_decomposition {s : ℕ} (w : Fin s → ℕ) (q : ℕ) :
    loadAt w q = 2 * halfLoadAt w q + diagonalLoadAt w q := by
  classical
  let f (p : Fin s × Fin s) :=
    if (p.1 : ℕ) < p.2 ∧ (p.1 : ℕ) + p.2 = q then min (w p.1) (w p.2) else 0
  let g (p : Fin s × Fin s) :=
    if p.1 = p.2 ∧ 2 * (p.1 : ℕ) = q then w p.1 else 0
  have hg : ∑ p : Fin s × Fin s, g p = diagonalLoadAt w q := by
    unfold diagonalLoadAt
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 2 * (i : ℕ) = q
    · simp [g, h, Finset.sum_ite_eq]
    · simp [g, h]
  have hf : ∑ p : Fin s × Fin s, f p.swap = ∑ p : Fin s × Fin s, f p := by
    exact Equiv.sum_comp (Equiv.prodComm _ _) f
  calc
    loadAt w q = ∑ p : Fin s × Fin s, (f p + f p.swap + g p) := by
      unfold loadAt
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ _
      rcases lt_trichotomy i j with h | rfl | h
      · have hn : ¬ j < i := not_lt_of_ge h.le
        have hne : i ≠ j := ne_of_lt h
        simp [f, g, hn, hne, h]
      · simp [f, g, two_mul]
      · have hn : ¬ i < j := not_lt_of_ge h.le
        have hne : i ≠ j := (ne_of_lt h).symm
        simp [f, g, hn, hne, h, Nat.add_comm, min_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf, hg]
      simp [halfLoadAt, f, two_mul]

theorem diagonal_load_le {s d : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d) (q : ℕ) :
    diagonalLoadAt w q ≤ d := by
  classical
  unfold diagonalLoadAt
  by_cases hex : ∃ i : Fin s, 2 * (i : ℕ) = q
  · obtain ⟨i, hi⟩ := hex
    have hu (j : Fin s) : (2 * (j : ℕ) = q) ↔ j = i := by
      constructor
      · intro hj
        apply Fin.ext
        omega
      · rintro rfl
        exact hi
    simpa [hu] using hw i
  · have hn (i : Fin s) : ¬ (2 * (i : ℕ) = q) := fun h => hex ⟨i, h⟩
    simp [hn]

theorem sum_load_eq {s : ℕ} (w : Fin s → ℕ) :
    (∑ q ∈ Finset.range (2 * s), loadAt w q) =
      ∑ p : Fin s × Fin s, min (w p.1) (w p.2) := by
  unfold loadAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [Finset.mem_range, show (p.1 : ℕ) + p.2 < 2 * s by omega]

theorem quadratic_load_bound {s d M : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d)
    (hload : ∀ q ∈ Finset.range (2 * s), loadAt w q ≤ 2 * M + d) :
    (∑ i, w i) ^ 2 ≤ d * (2 * s * (2 * M + d)) := by
  have hpoint (p : Fin s × Fin s) :
      w p.1 * w p.2 ≤ d * min (w p.1) (w p.2) := by
    rcases le_total (w p.1) (w p.2) with h | h
    · rw [min_eq_left h, mul_comm (w p.1)]
      exact Nat.mul_le_mul_right _ (hw p.2)
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right _ (hw p.1)
  have hsum : (∑ p : Fin s × Fin s, min (w p.1) (w p.2)) ≤
      2 * s * (2 * M + d) := by
    rw [← sum_load_eq]
    calc
      (∑ q ∈ Finset.range (2 * s), loadAt w q) ≤
          ∑ _q ∈ Finset.range (2 * s), (2 * M + d) := Finset.sum_le_sum hload
      _ = _ := by simp
  calc
    (∑ i, w i) ^ 2 = ∑ p : Fin s × Fin s, w p.1 * w p.2 := by
      rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ ∑ p : Fin s × Fin s, d * min (w p.1) (w p.2) :=
      Finset.sum_le_sum fun p _ => hpoint p
    _ = d * ∑ p : Fin s × Fin s, min (w p.1) (w p.2) := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hsum

theorem cubic_bound {s d M : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d)
    (hload : ∀ q ∈ Finset.range (2 * s), loadAt w q ≤ 2 * M + d)
    (hspine : s ≤ 2 * M + 2) (hstar : d ≤ 2 * M + 1) :
    (s + ∑ i, w i) ^ 2 ≤ 72 * (M + 1) ^ 3 := by
  let L := ∑ i, w i
  let k := M + 1
  have h₀ : L ^ 2 ≤ d * (2 * s * (2 * M + d)) := quadratic_load_bound w hw hload
  have hk : 0 < k := by omega
  have hs : s ≤ 2 * k := by omega
  have hd : d ≤ 2 * k := by omega
  have hm : 2 * M + d ≤ 4 * k := by omega
  have h₁ : L ^ 2 ≤ 32 * k ^ 3 := by
    calc
      L^2 ≤ d * (2 * s * (2 * M + d)) := h₀
      _ ≤ (2 * k) * ((2 * (2 * k)) * (4 * k)) :=
          Nat.mul_le_mul hd (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hm)
      _ = _ := by ring
  have h₂ : s ^ 2 ≤ 4 * k ^ 3 := by
    have hss : s*s ≤ (2*k)*(2*k) := Nat.mul_le_mul hs hs
    have hkk : k*k ≤ k*k*k := by simpa using Nat.mul_le_mul_left (k*k) (show 1 ≤ k by omega)
    nlinarith
  change (s + L)^2 ≤ 72 * k^3
  nlinarith [sq_nonneg ((s : ℤ) - L)]

theorem reflection_cubic_bound {s d M : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d)
    (hreflect : ∀ q, halfLoadAt w q ≤ M)
    (hspine : s ≤ 2 * M + 2) (hstar : d ≤ 2 * M + 1) :
    (s + ∑ i, w i) ^ 2 ≤ 72 * (M + 1) ^ 3 := by
  refine cubic_bound w hw (fun q _ => ?_) hspine hstar
  rw [load_decomposition]
  have h₁ := hreflect q
  have h₂ := diagonal_load_le w hw q
  omega

#print axioms reflection_cubic_bound
#print axioms quadratic_load_bound
#print axioms cubic_bound

def spineAdj {s : ℕ} (i j : Fin s) : Prop :=
  (i : ℕ) + 1 = j.val ∨ (j : ℕ) + 1 = i.val

def catAdj {s : ℕ} {w : Fin s → ℕ} (v u : Vert w) : Prop :=
  match v, u with
  | .inl i, .inl j => spineAdj i j
  | .inl i, .inr p => i = p.1
  | .inr p, .inl i => i = p.1
  | .inr _, .inr _ => False

def cat {s : ℕ} (w : Fin s → ℕ) : SimpleGraph (Vert w) where
  Adj := catAdj
  symm := by
    constructor
    rintro (v|v) (u|u) <;> simp [catAdj, spineAdj, or_comm]
  loopless := by
    constructor
    rintro (v|v) <;> simp [catAdj, spineAdj]

def base {s : ℕ} {w : Fin s → ℕ} : Vert w → Fin s
  | .inl i => i
  | .inr p => p.1

def lift {r s : ℕ} {w : Fin s → ℕ} {u : Fin r → ℕ}
    (f : Fin r → Fin s) (h : ∀ i, u i ≤ w (f i)) : Vert u → Vert w
  | .inl i => .inl (f i)
  | .inr ⟨i,k⟩ => .inr ⟨f i, ⟨k.val, k.isLt.trans_le (h i)⟩⟩

@[simp] theorem base_lift {r s : ℕ} {w : Fin s → ℕ} {u : Fin r → ℕ}
    (f : Fin r → Fin s) (h : ∀ i, u i ≤ w (f i)) (x : Vert u) :
    base (lift f h x) = f (base x) := by
  cases x with
  | inl i => rfl
  | inr p => cases p; rfl

def CatEmbedding {r s : ℕ} {w : Fin s → ℕ} {u : Fin r → ℕ}
    (f : Fin r ↪ Fin s) (h : ∀ i, u i ≤ w (f i))
    (ha : ∀ i j, spineAdj (f i) (f j) ↔ spineAdj i j) : cat u ↪g cat w where
  toFun := lift f h
  inj' := by
    rintro (i|⟨i,k⟩) (j|⟨j,l⟩) he
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj he))
    · contradiction
    · contradiction
    · have hs := Sum.inr.inj he
      have hi : i = j := f.injective (congrArg Sigma.fst hs)
      subst j
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun p : Σ i : Fin s, Fin (w i) => p.2.val) hs))))
  map_rel_iff' := by
    rintro (i|⟨i,k⟩) (j|⟨j,l⟩)
    · exact ha i j
    · exact f.injective.eq_iff
    · exact f.injective.eq_iff
    · rfl

private theorem cat_spine_forward {s : ℕ} (w : Fin s → ℕ)
    (i j : Fin s) (h : i ≤ j) : (cat w).Reachable (.inl i) (.inl j) := by
  have haux (k : ℕ) (j : Fin s) (he : j.val = i.val + k) :
      (cat w).Reachable (.inl i) (.inl j) := by
    induction k generalizing j with
    | zero =>
        have hji : j = i := Fin.ext (by simpa using he)
        subst j
        rfl
    | succ k ih =>
        have hj : j.val < s := j.isLt
        let t : Fin s := ⟨i.val + k, by omega⟩
        have hr := ih t rfl
        have hadj : (cat w).Adj (.inl t) (.inl j) := Or.inl (by simpa [t, Nat.add_assoc] using he.symm)
        exact hr.trans hadj.reachable
  exact haux (j.val - i.val) j (by
    have h' : i.val ≤ j.val := h
    omega)

theorem cat_spine_reach {s : ℕ} (w : Fin s → ℕ) (i j : Fin s) :
    (cat w).Reachable (.inl i) (.inl j) := by
  rcases le_total i j with h | h
  · exact cat_spine_forward w i j h
  · exact (cat_spine_forward w j i h).symm

theorem cat_connected {s : ℕ} (w : Fin s → ℕ) (hs : 0 < s) : (cat w).Connected := by
  let root : Fin s := ⟨0,hs⟩
  have reaches (v : Vert w) : (cat w).Reachable (.inl root) v := by
    rcases v with i | ⟨i,k⟩
    · exact cat_spine_reach w root i
    · exact (cat_spine_reach w root i).trans
        (show (cat w).Adj (.inl i) (.inr ⟨i,k⟩) from rfl).reachable
  have : Nonempty (Vert w) := ⟨.inl root⟩
  exact ⟨fun x y => (reaches x).symm.trans (reaches y)⟩

open scoped BigOperators

def leftIdx {s r : ℕ} (a : ℕ) (h : a+r ≤ s) : Fin r ↪ Fin s where
  toFun i := ⟨a + i.val, by have := i.isLt; omega⟩
  inj' := by intro i j h; apply Fin.ext; have he := congrArg Fin.val h; change a + i.val = a + j.val at he; omega

def rightIdx {s r : ℕ} (b : ℕ) (hs : b < s) (hr : r ≤ b+1) : Fin r ↪ Fin s where
  toFun i := ⟨b - i.val, (Nat.sub_le ..).trans_lt hs⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val h
    change b - i.val = b - j.val at he
    omega

theorem left_spineAdj {s r : ℕ} (a : ℕ) (h : a+r ≤ s) (i j : Fin r) :
    spineAdj (leftIdx a h i) (leftIdx a h j) ↔ spineAdj i j := by
  change (a+i.val+1 = a+j.val ∨ a+j.val+1 = a+i.val) ↔
    (i.val+1 = j.val ∨ j.val+1 = i.val)
  omega

theorem right_spineAdj {s r : ℕ} (b : ℕ) (hs : b < s) (hr : r ≤ b+1) (i j : Fin r) :
    spineAdj (rightIdx b hs hr i) (rightIdx b hs hr j) ↔ spineAdj i j := by
  change (b-i.val+1 = b-j.val ∨ b-j.val+1 = b-i.val) ↔
    (i.val+1 = j.val ∨ j.val+1 = i.val)
  have hi := i.isLt
  have hj := j.isLt
  omega

def reflects {s : ℕ} (w : Fin s → ℕ) {r a b : ℕ}
    (hl : a+r ≤ s) (hb : b < s) (hr : r ≤ b+1) (i : Fin r) :=
  min (w (leftIdx a hl i)) (w (rightIdx b hb hr i))

/-- Existence of a pair of edge-disjoint isomorphic connected subgraphs, using a
    common connected graph and two copies with disjoint edge ranges. -/
def hasTwins {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W)
    (f g : Copy H G), H.Connected ∧ m ≤ Nat.card H.edgeSet ∧
      Disjoint
        (Set.range fun e : H.edgeSet => e.val.map f)
        (Set.range fun e : H.edgeSet => e.val.map g)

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

private theorem leafEdges {s : ℕ} (w : Fin s → ℕ) :
    (∑ i, w i) ≤ Nat.card (cat w).edgeSet := by
  classical
  let f (p : Σ i : Fin s, Fin (w i)) : (cat w).edgeSet :=
    ⟨s(.inl p.1, .inr p), rfl⟩
  have hi : Function.Injective f := by
    intro p q h
    have he : s((Sum.inl p.1 : Vert w), Sum.inr p) = s(Sum.inl q.1, Sum.inr q) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with h | h
    · exact Sum.inr.inj h.2
    · exact (Sum.inl_ne_inr h.1).elim
  have hcard := Nat.card_le_card_of_injective f hi
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using hcard

theorem reflected_twins {s r a b : ℕ} (w : Fin s → ℕ)
    (hl : a+r ≤ s) (hb : b < s) (hr : r ≤ b+1)
    (hdisj : a+2*r ≤ b+1) (hpos : 0 < r) :
    hasTwins (cat w) (∑ i, reflects w hl hb hr i) := by
  classical
  let u := reflects w hl hb hr
  let f : cat u ↪g cat w :=
    CatEmbedding (leftIdx a hl) (fun i => min_le_left ..) (left_spineAdj a hl)
  let g : cat u ↪g cat w :=
    CatEmbedding (rightIdx b hb hr) (fun i => min_le_right ..) (right_spineAdj b hb hr)
  refine ⟨Vert u, inferInstance, cat u, f.toCopy, g.toCopy, cat_connected u hpos, leafEdges u, edgeRanges_disjoint ?_⟩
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

/-- Every strictly positive reflected load is realized by two actual
    edge-disjoint connected subgraphs of the encoded caterpillar. -/
theorem reflected_load_twins {s q : ℕ} (w : Fin s → ℕ)
    (hpos : 0 < halfLoadAt w q) : hasTwins (cat w) (halfLoadAt w q) := by
  classical
  have hq : q < 2*s := by
    by_contra h
    have hz : halfLoadAt w q = 0 := by
      unfold halfLoadAt
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ _
      have hi := i.isLt
      have hj := j.isLt
      have hne : i.val + j.val ≠ q := by omega
      simp [hne]
    omega
  obtain ⟨hl,hb,hr,hdisj,hcard⟩ := reflect_card_formula w hq
  have hnon : 0 < (q+1)/2-(q+1-s) := by
    by_contra h
    have hZ : (q+1)/2-(q+1-s) = 0 := by omega
    have hZ' : IsEmpty (Fin ((q+1)/2-(q+1-s))) := by rw [hZ]; infer_instance
    have hz : halfLoadAt w q = 0 := by
      rw [← hcard]
      simp
    omega
  rw [← hcard]
  exact reflected_twins w hl hb hr hdisj hnon

#print axioms reflected_load_twins

private theorem edgeRanges_disjoint_of_one {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : Copy H G}
    (h : ∀ x y : V, x ∈ Set.range f → x ∈ Set.range g →
        y ∈ Set.range f → y ∈ Set.range g → x = y) :
    Disjoint (Set.range (fun e : H.edgeSet => e.val.map f))
      (Set.range (fun e : H.edgeSet => e.val.map g)) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨⟨ef,hef⟩,hf⟩ ⟨⟨eg,heg⟩,hg⟩
  change ef.map f = e at hf
  change eg.map g = e at hg
  have he := hf.trans hg.symm
  clear hf hg heg
  revert hef he
  refine Sym2.inductionOn₂ ef eg ?_
  intro a b c d hab hmap
  change s(f a,f b) = s(g c,g d) at hmap
  have hn : a ≠ b := ((H.mem_edgeSet).mp hab).ne
  apply hn
  apply f.injective
  rcases Sym2.eq_iff.mp hmap with e | e
  · exact h _ _ ⟨a,rfl⟩ ⟨c,e.1.symm⟩ ⟨b,rfl⟩ ⟨d,e.2.symm⟩
  · exact h _ _ ⟨a,rfl⟩ ⟨d,e.1.symm⟩ ⟨b,rfl⟩ ⟨c,e.2.symm⟩

private theorem spineEdges {s : ℕ} (w : Fin s → ℕ) :
    s-1 ≤ Nat.card (cat w).edgeSet := by
  classical
  let x (i : Fin (s-1)) : Fin s := ⟨i.val, by have := i.isLt; omega⟩
  let y (i : Fin (s-1)) : Fin s := ⟨i.val+1, by have := i.isLt; omega⟩
  let f (i : Fin (s-1)) : (cat w).edgeSet := ⟨s(.inl (x i),.inl (y i)),Or.inl rfl⟩
  have hi : Function.Injective f := by
    intro i j heq
    have he : s((Sum.inl (x i) : Vert w), Sum.inl (y i)) =
        s(Sum.inl (x j), Sum.inl (y j)) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp he with h | h
    · have h' : (x i).val = (x j).val := congrArg Fin.val (Sum.inl.inj h.1)
      exact Fin.ext h'
    · have h1 : i.val = j.val+1 := congrArg Fin.val (Sum.inl.inj h.1)
      have h2 : i.val+1 = j.val := congrArg Fin.val (Sum.inl.inj h.2)
      omega
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hi

theorem spine_twins {s : ℕ} (w : Fin s → ℕ) (hs : 0 < s) :
    hasTwins (cat w) ((s-1)/2) := by
  classical
  let k := (s-1)/2
  let r := k+1
  let u : Fin r → ℕ := fun _ => 0
  have hl : 0+r ≤ s := by dsimp [r,k]; omega
  have hb : 2*k < s := by dsimp [k]; omega
  have hr : r ≤ 2*k+1 := by dsimp [r]; omega
  let f : cat u ↪g cat w := CatEmbedding (leftIdx 0 hl)
    (fun _ => Nat.zero_le _) (left_spineAdj 0 hl)
  let g : cat u ↪g cat w := CatEmbedding (rightIdx (2*k) hb hr)
    (fun _ => Nat.zero_le _) (right_spineAdj (2*k) hb hr)
  have hn : k ≤ Nat.card (cat u).edgeSet := (show k ≤ r-1 by simp [r]).trans (spineEdges u)
  refine ⟨Vert u, inferInstance, cat u, f.toCopy, g.toCopy,
    cat_connected u (by dsimp [r]; omega), hn, edgeRanges_disjoint_of_one ?_⟩
  have common (v : Vert w) (hf : v ∈ Set.range f) (hg : v ∈ Set.range g) :
      v = .inl ⟨k, by omega⟩ := by
    obtain ⟨x,rfl⟩ := hf
    obtain ⟨y,hey⟩ := hg
    rcases x with i|⟨i,h⟩
    · rcases y with j|⟨j,h⟩
      · change Sum.inl ((rightIdx (2*k) hb hr) j) =
            (Sum.inl ((leftIdx 0 hl) i) : Vert w) at hey
        have he : 2*k-j.val = 0+i.val := congrArg Fin.val (Sum.inl.inj hey)
        have hi := i.isLt
        have hj := j.isLt
        have e : 0+i.val = k := by dsimp [r] at hi hj; omega
        apply congrArg Sum.inl
        exact Fin.ext e
      · exact Fin.elim0 h
    · exact Fin.elim0 h
  intro x y hxf hxg hyf hyg
  exact (common x hxf hxg).trans (common y hyf hyg).symm

private def starMap {s k : ℕ} {w : Fin s → ℕ} (i : Fin s) (offset : ℕ)
    (h : offset+k ≤ w i) : Vert (fun _ : Fin 1 => k) → Vert w
  | .inl _ => .inl i
  | .inr ⟨_, ℓ⟩ => .inr ⟨i, ⟨offset+ℓ.val, by have hℓ : ℓ.val < k := ℓ.isLt; omega⟩⟩

private def starCopy {s k : ℕ} {w : Fin s → ℕ} (i : Fin s) (offset : ℕ)
    (h : offset+k ≤ w i) : Copy (cat (fun _ : Fin 1 => k)) (cat w) where
  toHom :=
    { toFun := starMap i offset h
      map_rel' := by
        rintro (a|⟨a,x⟩) (b|⟨b,y⟩) hab
        · change spineAdj a b at hab
          have hr : a = b := Subsingleton.elim _ _
          subst b
          simp [spineAdj] at hab
        · rfl
        · rfl
        · exact False.elim hab }
  injective' := by
    rintro (a|⟨a,x⟩) (b|⟨b,y⟩) e
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · contradiction
    · contradiction
    · have hr : a = b := Subsingleton.elim _ _
      subst b
      have he := congrArg (fun p : Σ i : Fin s, Fin (w i) => p.2.val) (Sum.inr.inj e)
      change offset+x.val = offset+y.val at he
      have hh : x = y := Fin.ext (by omega)
      subst y
      rfl

theorem star_twins {s : ℕ} (w : Fin s → ℕ) (i : Fin s) :
    hasTwins (cat w) (w i/2) := by
  classical
  let k := w i/2
  let u : Fin 1 → ℕ := fun _ => k
  let f := starCopy i 0 (show 0+k ≤ w i by dsimp [k]; omega)
  let g := starCopy i k (show k+k ≤ w i by dsimp [k]; omega)
  have hL : k ≤ Nat.card (cat u).edgeSet := by simpa [u] using leafEdges u
  refine ⟨Vert u, inferInstance, cat u, f, g, cat_connected u (by decide), hL,
    edgeRanges_disjoint_of_one ?_⟩
  have common (v : Vert w) (hf : v ∈ Set.range f) (hg : v ∈ Set.range g) :
      v = .inl i := by
    obtain ⟨x,rfl⟩ := hf
    obtain ⟨y,he⟩ := hg
    rcases x with j|⟨j,x⟩
    · rfl
    · rcases y with j|⟨j,y⟩
      · contradiction
      · have hs := congrArg (fun p : Σ i : Fin s, Fin (w i) => p.2.val) (Sum.inr.inj he)
        change k + y.val = 0 + x.val at hs
        have hx := x.isLt
        have hy := y.isLt
        change x.val < k at hx
        change y.val < k at hy
        omega
  intro x y hxf hxg hyf hyg
  exact (common x hxf hxg).trans (common y hyf hyg).symm

theorem hasTwins_mono {V : Type} {G : SimpleGraph V} {k m : ℕ}
    (h : hasTwins G m) (hk : k ≤ m) : hasTwins G k := by
  obtain ⟨W,hW,H,f,g,hc,hm,hdisj⟩ := h
  exact ⟨W,hW,H,f,g,hc,hk.trans hm,hdisj⟩

/-- Lower half of the order-of-growth theorem, for the standard path-and-leaves
    encoding of a caterpillar, with the exact edge-disjoint copy predicate. -/
theorem caterpillar_lower {s M : ℕ} (w : Fin s → ℕ) (hs : 0 < s)
    (h : ¬ hasTwins (cat w) (M+1)) :
    (s + ∑ i, w i)^2 ≤ 72 * (M+1)^3 := by
  have hmax (k : ℕ) (hk : hasTwins (cat w) k) : k ≤ M :=
    Nat.le_of_not_gt fun hgt => h (hasTwins_mono hk hgt)
  have hh i := hmax _ (star_twins w i)
  have hsp := hmax _ (spine_twins w hs)
  refine reflection_cubic_bound (d := 2*M+1) w (fun i => ?_) (fun q => ?_) (by omega) (by omega)
  · have hx := hh i
    omega
  · by_cases hn : 0 < halfLoadAt w q
    · exact hmax _ (reflected_load_twins w hn)
    · omega

#print axioms caterpillar_lower
/-- Any walk crossing the cut at a spine coordinate uses that spine edge. -/
theorem walk_has_spine_edge {s : ℕ} (w : Fin s → ℕ) {i j : Fin s}
    (hij : i.val+1 = j.val) {x y : Vert w} (hx : (base x).val ≤ i.val)
    (hy : i.val < (base y).val) (p : (cat w).Walk x y) :
    s((Sum.inl i : Vert w),Sum.inl j) ∈ p.edges := by
  let S : Set (Vert w) := {v | (base v).val ≤ i.val}
  obtain ⟨d, hd, ha, hb⟩ := p.exists_boundary_dart S hx (by exact not_le_of_gt hy)
  have hmem : d.edge ∈ p.edges := List.mem_map.mpr ⟨d,hd,rfl⟩
  have hadj := d.adj
  change (base d.fst).val ≤ i.val at ha
  change ¬ (base d.snd).val ≤ i.val at hb
  suffices he : d.edge = s((Sum.inl i : Vert w),Sum.inl j) from he ▸ hmem
  obtain ⟨⟨u,v⟩,hd'⟩ := d
  rcases u with u | u <;> rcases v with v | v
  · change u.val ≤ i.val at ha
    change ¬ v.val ≤ i.val at hb
    change spineAdj u v at hd'
    unfold spineAdj at hd'
    have hu : u = i := Fin.ext (by omega)
    have hv : v = j := Fin.ext (by omega)
    subst u
    subst v
    rfl
  · change u = v.1 at hd'
    subst u
    exact False.elim (hb ha)
  · change v = u.1 at hd'
    subst v
    exact False.elim (hb ha)
  · exact False.elim hd'

private theorem walk_has_leaf_edge {s : ℕ} (w : Fin s → ℕ)
    (l : Σ i : Fin s, Fin (w i)) {x : Vert w} (hx : x ≠ .inr l)
    (p : (cat w).Walk (.inr l) x) :
    s((Sum.inl l.1 : Vert w),Sum.inr l) ∈ p.edges := by
  let S : Set (Vert w) := {Sum.inr l}
  obtain ⟨d, hd, ha, hb⟩ := p.exists_boundary_dart S rfl hx
  change d.fst = .inr l at ha
  have hmem : d.edge ∈ p.edges := List.mem_map.mpr ⟨d,hd,rfl⟩
  suffices he : d.edge = s((Sum.inl l.1 : Vert w),Sum.inr l) from he ▸ hmem
  obtain ⟨⟨u,v⟩,hd'⟩ := d
  change u = .inr l at ha
  subst u
  rcases v with v|v
  · change v = l.1 at hd'
    subst v
    exact Sym2.eq_swap
  · exact False.elim hd'

theorem cat_isAcyclic {s : ℕ} (w : Fin s → ℕ) : (cat w).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro (i|l) (j|m) hadj
  · change spineAdj i j at hadj
    rcases hadj with hij | hji
    · apply isBridge_iff_forall_walk_mem_edges.mpr
      exact walk_has_spine_edge w hij (by rfl) (by change i.val < j.val; omega)
    · rw [Sym2.eq_swap]
      apply isBridge_iff_forall_walk_mem_edges.mpr
      exact walk_has_spine_edge w hji (by rfl) (by change j.val < i.val; omega)
  · change i = m.1 at hadj
    subst i
    rw [Sym2.eq_swap]
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro p
    rw [Sym2.eq_swap]
    exact walk_has_leaf_edge w m (by simp) p
  · change j = l.1 at hadj
    subst j
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro p
    rw [Sym2.eq_swap]
    exact walk_has_leaf_edge w l (by simp) p
  · exact False.elim hadj

theorem cat_isTree {s : ℕ} (w : Fin s → ℕ) (hs : 0 < s) :
    (cat w).IsTree := ⟨cat_connected w hs,cat_isAcyclic w⟩

private theorem forward_spine_walk_length {s : ℕ} (w : Fin s → ℕ)
    (i j : Fin s) (h : i ≤ j) :
    ∃ p : (cat w).Walk (.inl i) (.inl j), p.length = j.val-i.val := by
  have haux (k : ℕ) (j : Fin s) (he : j.val = i.val+k) :
      ∃ p : (cat w).Walk (.inl i) (.inl j), p.length = k := by
    induction k generalizing j with
    | zero =>
        have hji : j = i := Fin.ext (by simpa using he)
        subst j
        exact ⟨.nil,rfl⟩
    | succ k ih =>
        have hj := j.isLt
        let t : Fin s := ⟨i.val+k,by omega⟩
        obtain ⟨p,hp⟩ := ih t rfl
        have ha : (cat w).Adj (.inl t) (.inl j) := Or.inl (by simpa [t,Nat.add_assoc] using he.symm)
        refine ⟨p.concat ha, ?_⟩
        simp [hp]
  have h' : i.val ≤ j.val := h
  exact haux (j.val-i.val) j (by omega)

private theorem projection_le_walk {s : ℕ} (w : Fin s → ℕ)
    {x y : Vert w} (p : (cat w).Walk x y) :
    (base y).val ≤ (base x).val + p.length := by
  induction p with
  | nil => simp
  | @cons u v x h p ih =>
      suffices hv : (base v).val ≤ (base u).val+1 by simp only [Walk.length_cons]; omega
      rcases u with u | u <;> rcases v with v | v
      · change spineAdj u v at h
        unfold spineAdj at h
        change v.val ≤ u.val+1
        omega
      · change u = v.1 at h
        subst u
        change v.1.val ≤ v.1.val+1
        omega
      · change v = u.1 at h
        subst v
        change u.1.val ≤ u.1.val+1
        omega
      · exact False.elim h

theorem cat_spine_dist {s : ℕ} (w : Fin s → ℕ) (i j : Fin s) :
    (cat w).dist (.inl i) (.inl j) = j.val-i.val + (i.val-j.val) := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, this j i (le_of_not_ge hij), Nat.add_comm]
  obtain ⟨p,hp⟩ := forward_spine_walk_length w i j hij
  obtain ⟨q,hq⟩ := (cat_spine_reach w i j).exists_walk_length_eq_dist
  have hl := projection_le_walk w q
  change j.val ≤ i.val + q.length at hl
  have hdist := SimpleGraph.dist_le p
  have h' : i.val ≤ j.val := hij
  omega

def rulerMark (p i : ℕ) : ℕ := 2 * p * i + i^2 % p

theorem rulerMark_lt {p i : ℕ} (hi : i < p) : rulerMark p i < 2 * p^2 := by
  have hp : 0 < p := by omega
  have hmod : i^2 % p < p := Nat.mod_lt _ hp
  have hmul : 2*p*(i+1) ≤ 2*p*p := Nat.mul_le_mul_left _ (by omega)
  unfold rulerMark
  nlinarith

theorem rulerMark_strictMono (p : ℕ) (hp : 0 < p) : StrictMono (rulerMark p) := by
  intro i j hij
  have hmod : i^2 % p < p := Nat.mod_lt _ hp
  have hmul : 2*p*(i+1) ≤ 2*p*j := Nat.mul_le_mul_left _ (by exact hij)
  have he : 2*p*(i+1) = 2*p*i + 2*p := by ring
  unfold rulerMark
  exact lt_of_lt_of_le (show 2*p*i + i^2 % p < 2*p*(i+1) by omega)
    (hmul.trans (Nat.le_add_right _ _))

private theorem sum_quotient {p i j : ℕ} (hp : 0 < p) :
    (rulerMark p i + rulerMark p j) / (2*p) = i+j := by
  rw [rulerMark, rulerMark]
  have hh : 2*p*i + i^2 % p + (2*p*j + j^2 % p) =
      2*p*(i+j) + (i^2 % p + j^2 % p) := by ring
  rw [hh, Nat.mul_add_div (by omega), Nat.div_eq_of_lt]
  · simp
  · have hi := Nat.mod_lt (i^2) hp
    have hj := Nat.mod_lt (j^2) hp
    omega

theorem rulerMark_sidon {p i j k l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hi : i < p) (_hj : j < p) (hk : k < p) (hl : l < p)
    (heq : rulerMark p i + rulerMark p j = rulerMark p k + rulerMark p l) :
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  let : Fact p.Prime := ⟨hp⟩
  have hsN := congrArg (fun a : ℕ => a / (2*p)) heq
  simp only [sum_quotient hp.pos] at hsN
  have hs : (i : ZMod p) + j = (k : ZMod p) + l := by
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod p)) hsN
  have hmod := congrArg (fun a : ℕ => (a : ZMod p)) heq
  have hsq : (i : ZMod p)^2 + (j : ZMod p)^2 = (k : ZMod p)^2 + (l : ZMod p)^2 := by
    simpa [rulerMark, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod, ZMod.natCast_self] using hmod
  have hnon : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  have hpr : (i : ZMod p) * j = (k : ZMod p) * l := by
    apply mul_left_cancel₀ hnon
    calc
      (2 : ZMod p) * ((i : ZMod p) * j) =
          ((i : ZMod p) + j)^2 - ((i : ZMod p)^2 + (j : ZMod p)^2) := by ring
      _ = ((k : ZMod p) + l)^2 - ((k : ZMod p)^2 + (l : ZMod p)^2) := by rw [hs, hsq]
      _ = (2 : ZMod p) * ((k : ZMod p) * l) := by ring
  have hf : ((i : ZMod p) - k) * ((i : ZMod p) - l) = 0 := by
    calc
      ((i : ZMod p) - k) * ((i : ZMod p) - l) =
          (i : ZMod p)^2 - (i : ZMod p) * ((k : ZMod p) + l) + (k : ZMod p) * l := by ring
      _ = (i : ZMod p)^2 - (i : ZMod p) * ((i : ZMod p) + j) + (i : ZMod p) * j := by rw [← hs, ← hpr]
      _ = 0 := by ring
  have cast_inj {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  rcases mul_eq_zero.mp hf with h | h
  · have hik := cast_inj hi hk (sub_eq_zero.mp h)
    exact Or.inl ⟨hik, by omega⟩
  · have hil := cast_inj hi hl (sub_eq_zero.mp h)
    exact Or.inr ⟨hil, by omega⟩

theorem rulerMark_diff_unique {p i j k l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hij : i < j) (hkl : k < l) (hj : j < p) (hl : l < p)
    (heq : rulerMark p j - rulerMark p i = rulerMark p l - rulerMark p k) :
    i = k ∧ j = l := by
  have hA := rulerMark_strictMono p hp.pos hij
  have hB := rulerMark_strictMono p hp.pos hkl
  have heq' : rulerMark p j + rulerMark p k = rulerMark p l + rulerMark p i := by omega
  rcases rulerMark_sidon hp hp2 hj (hkl.trans hl) hl (hij.trans hj) heq' with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

theorem ruler_no_shared_pair {p i j k l : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hij : i < j) (hkl : k < l) (hj : j < p) (hl : l < p)
    (heq : rulerMark p j - rulerMark p i = rulerMark p l - rulerMark p k) :
    rulerMark p i = rulerMark p k ∧ rulerMark p j = rulerMark p l := by
  obtain ⟨rfl, rfl⟩ := rulerMark_diff_unique hp hp2 hij hkl hj hl heq
  exact ⟨rfl, rfl⟩

/-- Two support intervals with disjoint spine edge sets cannot both contain two
    marked endpoints at the same mutual distance. This is an abstract interval
    certificate; it does not assume a graph encoding or claim the graph transfer. -/
theorem no_common_branch_distance {p a b c d i j k l : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hij : i < j) (hkl : k < l)
    (hj : j < p) (hl : l < p)
    (ha : a ≤ rulerMark p i) (hb : rulerMark p j ≤ b)
    (hc : c ≤ rulerMark p k) (hd : rulerMark p l ≤ d)
    (hdisj : b ≤ c ∨ d ≤ a) :
    rulerMark p j - rulerMark p i ≠ rulerMark p l - rulerMark p k := by
  intro h
  obtain ⟨h1,h2⟩ := ruler_no_shared_pair hp hp2 hij hkl hj hl h
  have hlt := rulerMark_strictMono p hp.pos hij
  omega

#print axioms no_common_branch_distance

#print axioms rulerMark_diff_unique

private theorem copy_preserves_dist {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f : Copy H (cat w)) (x y : V) :
    (cat w).dist (f x) (f y) = H.dist x y := by
  obtain ⟨p,hp,hplen⟩ := hc.exists_path_of_dist x y
  have hreach : (cat w).Reachable (f x) (f y) := ⟨p.map f.toHom⟩
  obtain ⟨q,hq,hqlen⟩ := hreach.exists_path_of_dist
  have hp' := hp.map f.injective
  have he : p.map f.toHom = q :=
    by
      have : Subsingleton ((cat w).Path (f x) (f y)) := (cat_isAcyclic w).subsingleton_path _ _
      exact congrArg Subtype.val (Subsingleton.elim ⟨_,hp'⟩ ⟨_,hq⟩)
  have hh := congrArg Walk.length he
  rw [Walk.length_map,hplen,hqlen] at hh
  exact hh.symm

private theorem copy_has_spine_edge {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f : Copy H (cat w))
    {x y : V} {i j : Fin s} (hij : i.val+1 = j.val)
    (hx : (base (f x)).val ≤ i.val) (hy : i.val < (base (f y)).val) :
    s((Sum.inl i : Vert w),Sum.inl j) ∈ Set.range (fun e : H.edgeSet => e.val.map f) := by
  obtain ⟨p⟩ := hc x y
  have he := walk_has_spine_edge w hij hx hy (p.map f.toHom)
  rw [Walk.edges_map] at he
  obtain ⟨e,hem,hee⟩ := List.mem_map.mp he
  exact ⟨⟨e,p.edges_subset_edgeSet hem⟩,hee⟩

def isBranch {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c

private theorem copy_branch_is_heavy {s : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (f : Copy H (cat w)) {x : V} (hx : isBranch H x) :
    ∃ i : Fin s, f x = .inl i ∧ 0 < w i := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := hx
  have hA := f.toHom.map_rel ha
  have hB := f.toHom.map_rel hb
  have hC := f.toHom.map_rel hc
  have hab' : f a ≠ f b := fun e => hab (f.injective e)
  have hac' : f a ≠ f c := fun e => hac (f.injective e)
  have hbc' : f b ≠ f c := fun e => hbc (f.injective e)
  change (cat w).Adj (f x) (f a) at hA
  change (cat w).Adj (f x) (f b) at hB
  change (cat w).Adj (f x) (f c) at hC
  cases he : f x with
  | inr l =>
      rw [he] at hA hB
      cases ea : f a <;> cases eb : f b <;> rw [ea] at hA <;> rw [eb] at hB <;> rw [ea,eb] at hab'
      · rename_i a' b'
        change a' = l.1 at hA
        change b' = l.1 at hB
        exact False.elim (hab' (congrArg Sum.inl (hA.trans hB.symm)))
      · exact False.elim hB
      · exact False.elim hA
      · exact False.elim hA
  | inl i =>
      refine ⟨i,rfl,?_⟩
      rw [he] at hA hB hC
      by_contra hn
      have honly (v : Vert w) (h : (cat w).Adj (.inl i) v) :
          ∃ j : Fin s, v = .inl j ∧ spineAdj i j := by
        rcases v with j|⟨j,k⟩
        · exact ⟨j,rfl,h⟩
        · change i = j at h
          subst j
          exact False.elim (hn (Nat.zero_le _ |>.trans_lt k.isLt))
      obtain ⟨a',ea,ha'⟩ := honly _ hA
      obtain ⟨b',eb,hb'⟩ := honly _ hB
      obtain ⟨c',ec,hc'⟩ := honly _ hC
      rw [ea,eb] at hab'
      rw [ea,ec] at hac'
      rw [eb,ec] at hbc'
      have hne (u v : Fin s) (h : (Sum.inl u : Vert w) ≠ Sum.inl v) : u.val ≠ v.val :=
        fun e => h (congrArg Sum.inl (Fin.ext e))
      have h1 := hne _ _ hab'
      have h2 := hne _ _ hac'
      have h3 := hne _ _ hbc'
      unfold spineAdj at ha' hb' hc'
      omega

theorem at_most_one_branch {s p : ℕ} {w : Fin s → ℕ} {V : Type}
    {H : SimpleGraph V} (hc : H.Connected) (f g : Copy H (cat w))
    (hdisj : Disjoint (Set.range (fun e : H.edgeSet => e.val.map f))
                      (Set.range (fun e : H.edgeSet => e.val.map g)))
    (hp : p.Prime) (hp2 : 2 < p)
    (hmarks : ∀ i : Fin s, 0 < w i → ∃ a < p, i.val = rulerMark p a)
    {x y : V} (hx : isBranch H x) (hy : isBranch H y) : x = y := by
  by_contra hne
  obtain ⟨i,hfi,hi⟩ := copy_branch_is_heavy f hx
  obtain ⟨j,hfj,hj⟩ := copy_branch_is_heavy f hy
  obtain ⟨k,hgk,hk⟩ := copy_branch_is_heavy g hx
  obtain ⟨l,hgl,hl⟩ := copy_branch_is_heavy g hy
  obtain ⟨ia,hia,hii⟩ := hmarks i hi
  obtain ⟨ja,hja,hjj⟩ := hmarks j hj
  obtain ⟨ka,hka,hkk⟩ := hmarks k hk
  obtain ⟨la,hla,hll⟩ := hmarks l hl
  have hneq : i.val ≠ j.val := by
    intro h
    apply hne
    apply f.injective
    change f x = f y
    rw [hfi,hfj,Fin.ext h]
  have hneq' : k.val ≠ l.val := by
    intro h
    apply hne
    apply g.injective
    change g x = g y
    rw [hgk,hgl,Fin.ext h]
  have he : j.val-i.val + (i.val-j.val) = l.val-k.val + (k.val-l.val) := by
    rw [← cat_spine_dist w, ← cat_spine_dist w, ← hfi, ← hfj, ← hgk, ← hgl,
      copy_preserves_dist hc f, copy_preserves_dist hc g]
  have hmi := rulerMark_strictMono p hp.pos
  have hs (a b : Fin s) (a' b' : ℕ) (ha : a.val = rulerMark p a') (hb : b.val = rulerMark p b')
      (h : a.val < b.val) : a' < b' := by
    by_contra hn
    have h' := hmi.monotone (not_lt.mp hn)
    omega
  have hsame : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    rcases lt_or_gt_of_ne hneq with h | h <;> rcases lt_or_gt_of_ne hneq' with h' | h'
    · have hn : rulerMark p ja - rulerMark p ia = rulerMark p la - rulerMark p ka := by omega
      obtain ⟨e1,e2⟩ := rulerMark_diff_unique hp hp2 (hs _ _ _ _ hii hjj h) (hs _ _ _ _ hkk hll h') hja hla hn
      exact Or.inl ⟨Fin.ext (by simp [hii,hkk,e1]),Fin.ext (by simp [hjj,hll,e2])⟩
    · have hn : rulerMark p ja - rulerMark p ia = rulerMark p ka - rulerMark p la := by omega
      obtain ⟨e1,e2⟩ := rulerMark_diff_unique hp hp2 (hs _ _ _ _ hii hjj h) (hs _ _ _ _ hll hkk h') hja hka hn
      exact Or.inr ⟨Fin.ext (by simp [hii,hll,e1]),Fin.ext (by simp [hjj,hkk,e2])⟩
    · have hn : rulerMark p ia - rulerMark p ja = rulerMark p la - rulerMark p ka := by omega
      obtain ⟨e1,e2⟩ := rulerMark_diff_unique hp hp2 (hs _ _ _ _ hjj hii h) (hs _ _ _ _ hkk hll h') hia hla hn
      exact Or.inr ⟨Fin.ext (by simp [hii,hll,e2]),Fin.ext (by simp [hjj,hkk,e1])⟩
    · have hn : rulerMark p ia - rulerMark p ja = rulerMark p ka - rulerMark p la := by omega
      obtain ⟨e1,e2⟩ := rulerMark_diff_unique hp hp2 (hs _ _ _ _ hjj hii h) (hs _ _ _ _ hll hkk h') hia hka hn
      exact Or.inl ⟨Fin.ext (by simp [hii,hkk,e2]),Fin.ext (by simp [hjj,hll,e1])⟩
  have cross {a b : Fin s} {u v u' v' : V} (hab : a.val < b.val)
      (hf1 : f u = .inl a) (hf2 : f v = .inl b)
      (hg1 : g u' = .inl a) (hg2 : g v' = .inl b) : False := by
    let t : Fin s := ⟨a.val+1,by have := b.isLt; omega⟩
    have h1 : (base (f u)).val ≤ a.val := by rw [hf1]; rfl
    have h2 : a.val < (base (f v)).val := by rw [hf2]; exact hab
    have h3 : (base (g u')).val ≤ a.val := by rw [hg1]; rfl
    have h4 : a.val < (base (g v')).val := by rw [hg2]; exact hab
    exact Set.disjoint_left.mp hdisj
      (copy_has_spine_edge hc f (j := t) rfl h1 h2)
      (copy_has_spine_edge hc g (j := t) rfl h3 h4)
  rcases hsame with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases lt_or_gt_of_ne hneq with h | h
  · exact cross h hfi hfj hgk hgl
  · exact cross h hfj hfi hgl hgk
  · exact cross h hfi hfj hgl hgk
  · exact cross h hfj hfi hgk hgl

private instance cat_decidableAdj {s : ℕ} (w : Fin s → ℕ) : DecidableRel (cat w).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i.val+1 = j.val ∨ j.val+1 = i.val))
  | .inl i, .inr p => inferInstanceAs (Decidable (i = p.1))
  | .inr p, .inl i => inferInstanceAs (Decidable (i = p.1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private theorem leaf_degree_le {s : ℕ} (w : Fin s → ℕ)
    (l : Σ i : Fin s, Fin (w i)) :
    (cat w).degree (.inr l) ≤ 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have h : (cat w).neighborFinset (.inr l) ⊆ {Sum.inl l.1} := by
    intro v hv
    have ha := ((cat w).mem_neighborFinset _ _).mp hv
    rcases v with v|v
    · change v = l.1 at ha
      simp [ha]
    · exact False.elim ha
  simpa using Finset.card_le_card h

private theorem spine_degree_le {s : ℕ} (w : Fin s → ℕ) (i : Fin s) :
    (cat w).degree (.inl i) ≤ w i+2 := by
  classical
  let A : Finset (Fin s) := Finset.univ.filter (spineAdj i)
  let B : Finset (Fin (w i)) := Finset.univ
  let a : Fin s ↪ Vert w := ⟨Sum.inl, Sum.inl_injective⟩
  let b : Fin (w i) ↪ Vert w := ⟨fun j => .inr ⟨i,j⟩, by
    intro x y h
    exact Fin.ext (congrArg (fun p : Σ i : Fin s, Fin (w i) => p.2.val) (Sum.inr.inj h))⟩
  have hA : A.card ≤ 2 := by
    by_contra hn
    obtain ⟨a,b,c,ha,hb,hc,haB,haC,hbC⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < A.card)
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    have h1 : a.val ≠ b.val := fun e => haB (Fin.ext e)
    have h2 : a.val ≠ c.val := fun e => haC (Fin.ext e)
    have h3 : b.val ≠ c.val := fun e => hbC (Fin.ext e)
    unfold spineAdj at ha' hb' hc'
    omega
  have h : (cat w).neighborFinset (.inl i) ⊆ A.map a ∪ B.map b := by
    intro v hv
    have ha := ((cat w).mem_neighborFinset _ _).mp hv
    rcases v with v|⟨j,v⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    · change i = j at ha
      subst j
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  rw [← card_neighborFinset_eq_degree]
  calc
    _ ≤ (A.map a ∪ B.map b).card := Finset.card_le_card h
    _ ≤ A.card + w i := by
      simpa [B] using Finset.card_union_le (A.map a) (B.map b)
    _ ≤ _ := by omega

private theorem branch_iff_degree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) : isBranch H x ↔ 2 < H.degree x := by
  rw [← card_neighborFinset_eq_degree, Finset.two_lt_card_iff]
  unfold isBranch
  simp only [mem_neighborFinset]
  constructor
  · rintro ⟨a,b,c,h1,h2,h3,h4,h5,h6⟩
    exact ⟨a,b,c,h4,h5,h6,h1,h2,h3⟩
  · rintro ⟨a,b,c,h4,h5,h6,h1,h2,h3⟩
    exact ⟨a,b,c,h1,h2,h3,h4,h5,h6⟩

private theorem copy_edge_bound {s d : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d) {V : Type} [Fintype V] (H : SimpleGraph V)
    (f : Copy H (cat w)) (hc : H.Connected)
    (hbranch : ∀ {x y}, isBranch H x → isBranch H y → x = y) :
    Nat.card H.edgeSet ≤ s+d+1 := by
  classical
  have ht : H.IsTree := ⟨hc,(cat_isAcyclic w).comap f.toHom f.injective⟩
  let Z := Finset.univ.filter (fun x : V => H.degree x ≤ 1)
  have hZle (x : V) (p : Σ i : Fin s, Fin (w i)) (he : f x = .inr p) : x ∈ Z := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (f.degree_le x).trans (he ▸ leaf_degree_le w p)
  have hV : Fintype.card V ≤ s + Z.card := by
    let P := Finset.univ.filter (fun x : V => ¬ H.degree x ≤ 1)
    let F (x : P) : Fin s := base (f x)
    have hFi : Function.Injective F := by
      intro x y he
      apply Subtype.ext
      apply f.injective
      have hx : ¬ H.degree x ≤ 1 := (Finset.mem_filter.mp x.property).2
      have hy : ¬ H.degree y ≤ 1 := (Finset.mem_filter.mp y.property).2
      change f x = f y
      change base (f x) = base (f y) at he
      cases ex : f x with
      | inr l => exact False.elim (hx (Finset.mem_filter.mp (hZle x l ex)).2)
      | inl i =>
          cases ey : f y with
          | inr l => exact False.elim (hy (Finset.mem_filter.mp (hZle y l ey)).2)
          | inl j => exact congrArg Sum.inl (by simpa [base,ex,ey] using he)
    have hb : P.card ≤ s := by simpa using Fintype.card_le_of_injective F hFi
    have hsplit : Z.card + P.card = Fintype.card V := by
      simpa [Z,P] using (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (fun x => H.degree x ≤ 1))
    omega
  obtain ⟨v,hv⟩ : ∃ v : V, ∀ x, isBranch H x → x = v := by
    by_cases hb : ∃ v, isBranch H v
    · obtain ⟨v,hv⟩ := hb
      exact ⟨v,fun x hx => hbranch hx hv⟩
    · exact ⟨Classical.choice hc.nonempty,fun x hx => False.elim (hb ⟨x,hx⟩)⟩
  have hMax (x : V) : H.degree x ≤ d+2 := by
    refine (f.degree_le x).trans ?_
    cases h : f x with
    | inl i => exact (spine_degree_le w i).trans (by have := hw i; omega)
    | inr l => exact (leaf_degree_le w l).trans (by omega)
  have hpt (x : V) :
      H.degree x + (if H.degree x ≤ 1 then 1 else 0) ≤ 2 + (if x=v then d else 0) := by
    by_cases hn : H.degree x ≤ 1
    · simp [hn]
      omega
    · simp [hn]
      by_cases hex : x = v
      · simpa [hex,Nat.add_comm] using hMax x
      · simp [hex]
        by_contra hh
        exact hex (hv x ((branch_iff_degree H x).mpr (by omega)))
  have hcard := ht.card_edgeFinset
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hcount : (∑ x : V, if H.degree x ≤ 1 then 1 else 0) = Z.card := by
    simp [Z]
  have hh : (∑ x : V, (H.degree x + (if H.degree x ≤ 1 then 1 else 0))) ≤
             ∑ x : V, (2 + (if x=v then d else 0)) := Finset.sum_le_sum (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib] at hh
  rw [hcount,hsum] at hh
  have hr : (∑ x : V, (2 : ℕ)) + ∑ x : V, (if x = v then d else 0) = 2 * Fintype.card V + d := by
    simp [Nat.mul_comm]
  rw [hr] at hh
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

/-- Graph upper bound for any caterpillar with branch supports among the
    Erdős–Turán ruler marks. -/
theorem caterpillar_marked_upper {s p d m : ℕ} (w : Fin s → ℕ)
    (hw : ∀ i, w i ≤ d) (hp : p.Prime) (hp2 : 2 < p)
    (hmarks : ∀ i : Fin s, 0 < w i → ∃ a < p, i.val = rulerMark p a)
    (htwins : hasTwins (cat w) m) : m ≤ s+d+1 := by
  obtain ⟨W,hW,H,f,g,hc,hm,hdisj⟩ := htwins
  have hbranch {x y : W} (hx : isBranch H x) (hy : isBranch H y) : x = y :=
    at_most_one_branch hc f g hdisj hp hp2 hmarks hx hy
  exact hm.trans (copy_edge_bound w hw H f hc hbranch)

/-- At every finite size n that accommodates the spine, distribute the remaining
    leaves over the p Sidon positions, rounded as evenly as possible. -/
theorem caterpillar_upper_family {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 2*p^2 ≤ n) :
    ∃ w : Fin (2*p^2) → ℕ, 2*p^2 + (∑ i, w i) = n ∧
      ∀ m, hasTwins (cat w) m → m ≤ 2*p^2+(n-2*p^2)/p+2 := by
  classical
  let q := (n-2*p^2)/p
  let r := (n-2*p^2)%p
  let l (a : Fin p) := q + (if a.val < r then 1 else 0)
  let e : Fin p ↪ Fin (2*p^2) :=
    ⟨fun a => ⟨rulerMark p a.val,rulerMark_lt a.isLt⟩,
      fun a b h => Fin.ext ((rulerMark_strictMono p hp.pos).injective (congrArg Fin.val h))⟩
  let w (i : Fin (2*p^2)) := ∑ a : Fin p, if e a = i then l a else 0
  have hl (a : Fin p) : l a ≤ q+1 := by unfold l; split <;> omega
  have hw (i : Fin (2*p^2)) : w i ≤ q+1 := by
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      simpa [w, e.injective.eq_iff] using hl a
    · have H (a : Fin p) : ¬ e a = i := fun ha => h ⟨a,ha⟩
      simp [w,H]
  have hmarks (i : Fin (2*p^2)) (hi : 0 < w i) : ∃ a < p, i.val = rulerMark p a := by
    by_contra h
    have H (a : Fin p) : ¬ e a = i := fun ha => h ⟨a.val,a.isLt,(congrArg Fin.val ha).symm⟩
    simp [w,H] at hi
  have hr : r < p := Nat.mod_lt _ hp.pos
  have hsR : (∑ a : Fin p, if a.val < r then (1 : ℕ) else 0) = r := by
    classical
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun a : Fin p => a.val < r)).card = r := by
      let emb : Fin r ↪ Fin p := ⟨fun a => ⟨a.val, a.isLt.trans hr⟩,
        fun _ _ h => Fin.ext (congrArg (fun a : Fin p => a.val) h)⟩
      have hset : Finset.univ.map emb = Finset.univ.filter (fun a : Fin p => a.val < r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨by rintro ⟨a,rfl⟩; exact a.isLt,
          fun hi => ⟨⟨i.val,hi⟩,rfl⟩⟩
      rw [← hset, Finset.card_map,Finset.card_univ,Fintype.card_fin]
    simp [hcard]
  have hsv : 2*p^2 + ∑ i, w i = n := by
    have hsW : (∑ i, w i) = ∑ a, l a := by
      unfold w
      rw [Finset.sum_comm]
      simp
    rw [hsW]
    unfold l
    rw [Finset.sum_add_distrib, hsR]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmod : r + p*q = n-2*p^2 := Nat.mod_add_div _ _
    change 2*p^2 + (p*q+r) = n
    omega
  refine ⟨w,hsv, fun m hm => ?_⟩
  have hh := caterpillar_marked_upper w hw hp hp2 hmarks hm
  dsimp [q] at hh
  omega

theorem caterpillar_upper_all_sizes {n : ℕ} (hn : 512 ≤ n) :
    ∃ s > 0, ∃ w : Fin s → ℕ, s+(∑ i, w i) = n ∧
      ∀ m, hasTwins (cat w) m → m^3 ≤ 5832*n^2 := by
  let b := Nat.nthRoot 3 n
  have hb : 8 ≤ b := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by simpa)
  have hb3 : b^3 ≤ n := Nat.pow_nthRoot_le (.inl (by decide : 3 ≠ 0))
  have hn3 : n < (b+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) n
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.bertrand b (by omega)
  have hpp : p^2 ≤ (2*b)^2 := Nat.pow_le_pow_left hp2 2
  have hs : 2*p^2 ≤ n := by
    have ht : 8*b^2 ≤ b^3 := by
      have hbb := Nat.mul_le_mul_left (b^2) hb
      nlinarith
    nlinarith
  obtain ⟨w, hw, hwin⟩ := caterpillar_upper_family hp (by omega) hs
  refine ⟨2*p^2, by have := hp.pos; positivity, w, hw, ?_⟩
  intro m hm
  have hm' := hwin _ hm
  have hpower : (b+1)^3 ≤ (2*b)^3 := Nat.pow_le_pow_left (by omega) 3
  have hdiv : (n-2*p^2)/p ≤ 8*b^2 := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    calc
      n-2*p^2 ≤ n := Nat.sub_le ..
      _ < (b+1)^3 := hn3
      _ ≤ (2*b)^3 := hpower
      _ = (8*b^2)*b := by ring
      _ ≤ (8*b^2)*p := Nat.mul_le_mul_left _ hp1.le
  have h18 : m ≤ 18*b^2 := by nlinarith
  have hpow : m^3 ≤ (18*b^2)^3 := Nat.pow_le_pow_left h18 3
  have hb6 : (b^3)^2 ≤ n^2 := Nat.pow_le_pow_left hb3 2
  calc
    m^3 ≤ (18*b^2)^3 := hpow
    _ = 5832*(b^3)^2 := by ring
    _ ≤ 5832*n^2 := Nat.mul_le_mul_left _ hb6

theorem cat_order {s : ℕ} (w : Fin s → ℕ) :
    Fintype.card (Vert w) = s + ∑ i, w i := by
  simp [Fintype.card_sum, Fintype.card_sigma]

theorem hasTwins_copy {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : Copy G G') {m : ℕ} (h : hasTwins G m) : hasTwins G' m := by
  obtain ⟨W,hW,H,f,g,hc,hm,hd⟩ := h
  refine ⟨W,hW,H,e.comp f,e.comp g,hc,hm,?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha⟩ ⟨b,hb⟩
  change a.val.map (⇑e ∘ ⇑f) = z at ha
  change b.val.map (⇑e ∘ ⇑g) = z at hb
  rw [← Sym2.map_map] at ha hb
  have heq := Sym2.map.injective e.injective (ha.trans hb.symm)
  exact Set.disjoint_left.mp hd ⟨a,rfl⟩ ⟨b,heq.symm⟩

def isCaterpillar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ s > 0, ∃ w : Fin s → ℕ, Nonempty (cat w ≃g G)

/-- Explicit lower-side finite threshold, invariant under relabeling. -/
theorem universal_lower_threshold {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : isCaterpillar G) {k : ℕ} (hk : 72*k^3 < (Fintype.card V)^2) :
    hasTwins G k := by
  obtain ⟨s,hs,w,⟨e⟩⟩ := hG
  have hsize : s+(∑ i,w i) = Fintype.card V := (cat_order w).symm.trans (Fintype.card_congr e.toEquiv)
  apply hasTwins_copy e.toCopy
  by_cases hk0 : k = 0
  · exact hasTwins_mono (spine_twins w hs) (by omega)
  · by_contra h
    have h' : ¬ hasTwins (cat w) ((k-1)+1) := by
      have heq : k-1+1 = k := by omega
      simpa only [heq] using h
    have H := caterpillar_lower w hs h'
    have heq : k-1+1 = k := by omega
    rw [hsize,heq] at H
    omega

/-- Exact-order upper construction at every sufficiently large order. -/
theorem existential_upper_threshold {n : ℕ} (hn : 512 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), isCaterpillar G ∧
      Fintype.card V = n ∧ ∀ m, hasTwins G m → m^3 ≤ 5832*n^2 := by
  obtain ⟨s,hs,w,hw,hupper⟩ := caterpillar_upper_all_sizes hn
  exact ⟨Vert w,inferInstance,cat w,⟨s,hs,w,⟨Iso.refl (G := cat w)⟩⟩,(cat_order w).trans hw,hupper⟩

#print axioms universal_lower_threshold
#print axioms existential_upper_threshold

#print axioms caterpillar_upper_all_sizes

#print axioms caterpillar_upper_family

#print axioms caterpillar_marked_upper

#print axioms at_most_one_branch
#print axioms cat_isTree
#print axioms cat_spine_dist
#print axioms reflected_twins
end CaterpillarTwins
