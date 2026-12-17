import REGSBase
import Mathlib.Data.Sigma.Order
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace REGS.ExtensionRatio

open scoped BigOperators
open Nat

theorem rank_factorial_card_lower {n k : ℕ} (B : ArcRel (Fin n))
    (r : Fin n → Fin k) (hr : ∀ ⦃x y⦄, B x y → r x < r y) :
    (∏ i : Fin k, (Fintype.card {x // r x = i}) !) ≤ extCount n B := by
  classical
  let L := Σₗ i : Fin k, {x : Fin n // r x = i}
  let e : L ≃ Fin n := Equiv.sigmaFiberEquiv r
  let o : Fin n ≃o L := Fintype.orderIsoFinOfCardEq L
    ((Fintype.card_congr e).trans (Fintype.card_fin n))
  let p : Equiv.Perm (Fin n) := e.symm.trans o.symm.toEquiv
  have hP {x y : Fin n} (h : r x < r y) : p x < p y := by
    apply o.symm.strictMono
    exact Sigma.Lex.left _ _ h
  let f (g : {g : Equiv.Perm (Fin n) // r ∘ g = r}) :
      {p : Equiv.Perm (Fin n) // TopOrder B p} :=
    ⟨g.val.trans p, by
      intro x y h
      have hx := congrFun g.property x
      have hy := congrFun g.property y
      have hh : r (g.val x) < r (g.val y) := by
        change r (g.val x) = r x at hx
        change r (g.val y) = r y at hy
        rw [hx, hy]
        exact hr h
      exact hP hh⟩
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply p.injective
    exact congrArg (fun a : {p : Equiv.Perm (Fin n) // TopOrder B p} => a.val x) he
  rw [← DomMulAct.stabilizer_card r]
  exact Fintype.card_le_of_injective f hf

theorem pow_two_sub_one_le_factorial (m : ℕ) (hm : 1 ≤ m) :
    2^(m-1) ≤ m ! := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  simp only [Nat.succ_sub_one]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.factorial_succ]
    rw [mul_comm (2^a)]
    exact Nat.mul_le_mul (by omega) ih

theorem pow_two_sub_rank_le_extCount {n k : ℕ} (B : ArcRel (Fin n))
    (r : Fin n → Fin k) (hs : Function.Surjective r)
    (hr : ∀ ⦃x y⦄, B x y → r x < r y) :
    2^(n-k) ≤ extCount n B := by
  classical
  let m (i : Fin k) := Fintype.card {x // r x = i}
  have hm (i : Fin k) : 1 ≤ m i := by
    obtain ⟨x,hx⟩ := hs i
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have hsum : (∑ i, m i) = n := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv r)).trans (Fintype.card_fin n)
  have hsums : (∑ i : Fin k, (m i-1)) = n-k := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hm i), hsum]
    simp
  calc
    _ = ∏ i : Fin k, 2^(m i-1) := by rw [Finset.prod_pow_eq_pow_sum, hsums]
    _ ≤ ∏ i : Fin k, (m i) ! :=
      Finset.prod_le_prod' (fun i _ => pow_two_sub_one_le_factorial _ (hm i))
    _ ≤ extCount n B := rank_factorial_card_lower B r hr

#print axioms rank_factorial_card_lower
#print axioms pow_two_sub_rank_le_extCount
end REGS.ExtensionRatio

namespace REGS.ExtensionRatio

/-- A directed chain of `m` arcs ending at a specified vertex. In a DAG it
cannot repeat a vertex, since every arc increases a topological order. -/
inductive ArcLength {V : Type} (B : ArcRel V) : ℕ → V → Prop
  | zero (x) : ArcLength B 0 x
  | step {m x y} : ArcLength B m x → B x y → ArcLength B (m+1) y

theorem pow_two_sub_longest_arcLength_le_extCount {n k : ℕ} (B : ArcRel (Fin n))
    (hmax : ∀ m x, ArcLength B m x → m < k)
    (hatt : ∃ x, ArcLength B (k-1) x) :
    2^(n-k) ≤ extCount n B := by
  classical
  obtain ⟨x₀,h₀⟩ := hatt
  have hk : 0 < k := by have := hmax _ _ h₀; omega
  let s (x : Fin n) := (Finset.range k).filter (fun d => ArcLength B d x)
  have hs (x : Fin n) : (s x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, .zero x⟩⟩
  let m (x : Fin n) := (s x).max' (hs x)
  have hm (x : Fin n) : ArcLength B (m x) x :=
    (Finset.mem_filter.mp (Finset.max'_mem (s x) (hs x))).2
  have hm_lt (x : Fin n) : m x < k := hmax _ _ (hm x)
  have hm_max {d : ℕ} {x : Fin n} (h : ArcLength B d x) : d ≤ m x :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmax _ _ h),h⟩)
  have rise {x y : Fin n} (h : B x y) : m x < m y :=
    hm_max (.step (hm x) h)
  have pred_rank {j : ℕ} {x : Fin n} (h : m x = j+1) : ∃ y, m y = j := by
    have hx := hm x
    rw [h] at hx
    cases hx with
    | step hy he =>
      rename_i y
      refine ⟨y,?_⟩
      have h₁ := hm_max hy
      have h₂ := rise he
      omega
  have downward (a : ℕ) :
      (∃ x, m x = a) → ∀ j ≤ a, ∃ x, m x = j := by
    induction a with
    | zero =>
      intro h j hj
      have : j = 0 := by omega
      simpa [this] using h
    | succ a ih =>
      intro h j hj
      by_cases hh : j = a+1
      · simpa [hh] using h
      · obtain ⟨x,hx⟩ := h
        exact ih (pred_rank hx) j (by omega)
  let r (x : Fin n) : Fin k := ⟨m x, hm_lt x⟩
  have ht : m x₀ = k-1 := by have := hm_max h₀; have := hm_lt x₀; omega
  have surj : Function.Surjective r := by
    intro i
    obtain ⟨x,hx⟩ := downward (k-1) ⟨x₀,ht⟩ i.val (by have := i.isLt; omega)
    exact ⟨x,Fin.ext hx⟩
  exact pow_two_sub_rank_le_extCount B r surj (fun {_ _} h => rise h)

theorem arcLength_le_topOrder {n : ℕ} {B : ArcRel (Fin n)} {p : Equiv.Perm (Fin n)}
    (hp : TopOrder B p) {m : ℕ} {x : Fin n} (h : ArcLength B m x) :
    m ≤ (p x).val := by
  induction h with
  | zero => omega
  | step _ he ih =>
    have hv := hp he
    change (p _).val < (p _).val at hv
    omega

theorem acyclic_has_longest_arcLength {n : ℕ} (hn : 0 < n)
    (B : ArcRel (Fin n)) (hB : Acyclic B) :
    ∃ k, 0 < k ∧ (∀ m x, ArcLength B m x → m < k) ∧
      (∃ x, ArcLength B (k-1) x) ∧ 2^(n-k) ≤ extCount n B := by
  classical
  obtain ⟨p,hp⟩ := finite_acyclic_has_topOrder hB
  have hb {m x} (h : ArcLength B m x) : m < n :=
    (arcLength_le_topOrder hp h).trans_lt (p x).isLt
  let s := (Finset.range n).filter (fun m => ∃ x, ArcLength B m x)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hn, ⟨⟨0,hn⟩,.zero _⟩⟩⟩
  let k := s.max' hs + 1
  have hmax (m x) (h : ArcLength B m x) : m < k :=
    Nat.lt_succ_of_le (Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hb h),⟨x,h⟩⟩))
  have hatt : ∃ x, ArcLength B (k-1) x := by
    simpa [k] using (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  exact ⟨k,by omega,hmax,hatt,pow_two_sub_longest_arcLength_le_extCount B hmax hatt⟩

#print axioms pow_two_sub_longest_arcLength_le_extCount
#print axioms acyclic_has_longest_arcLength
end REGS.ExtensionRatio
