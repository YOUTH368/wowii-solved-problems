import HyperCube

noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}

/-- A common multiplicity function on both sides, with sign determined by membership.
A positive sign represents an edge in the deletion list, a negative sign an insertion. -/
def net (x : Bits n) (f : Edge n → ℕ) (e : Edge n) : ℤ :=
  if e ∈ graph x then f e else -(f e : ℤ)

def balanced (x : Bits n) (f : Edge n → ℕ) : Prop :=
  ∀ v : V n, ∑ e ∈ (allEdges n).filter (fun e => v ∈ e), net x f e = 0

/-- The two lists have length t. If distinct is true, every count is at most 1. -/
def trade (x : Bits n) (distinct : Bool) (t : ℕ) : Prop :=
  ∃ f : Edge n → ℕ, balanced x f ∧
    (∑ e ∈ allEdges n, if e ∈ graph x then f e else 0) = t ∧
    (∑ e ∈ allEdges n, if e ∈ graph x then 0 else f e) = t ∧
    (distinct = true → ∀ e ∈ allEdges n, f e ≤ 1)

lemma forced_support {x : Bits n} {f : Edge n → ℕ} (hb : balanced x f) :
    ∀ e ∈ allEdges n, e ∉ zero n → f e = 0 := by
  have hs : (∑ e ∈ allEdges n, net x f e * edgeWeight e) = 0 := by
    calc
      _ = ∑ e ∈ allEdges n, ∑ v : V n, if v ∈ e then net x f e * w v else 0 := by
        apply sum_congr rfl
        intro e _
        rw [edgeWeight,mul_sum,← sum_filter]
        simp
      _ = ∑ v : V n, ∑ e ∈ allEdges n, if v ∈ e then net x f e * w v else 0 := sum_comm
      _ = 0 := by
        apply sum_eq_zero
        intro v _
        rw [← sum_filter,← sum_mul,hb v,zero_mul]
  have hp : ∀ e ∈ allEdges n, 0 ≤ net x f e * edgeWeight e := by
    intro e he
    unfold net
    split
    · rename_i h
      apply mul_nonneg (by omega)
      rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).2.le
      · exact (zero_sound (matching_sub x h)).2.ge
    · rename_i h
      apply mul_nonneg_of_nonpos_of_nonpos (by omega)
      by_contra! h'
      exact h (mem_union_left _ (mem_filter.mpr ⟨he,h'⟩))
  intro e he hn
  have hw : edgeWeight e ≠ 0 := fun h => hn (by rw [← zero_exact]; exact mem_filter.mpr ⟨he,h⟩)
  have hz := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp hs e he)).resolve_right hw
  unfold net at hz
  split at hz <;> omega

lemma links_C (i : I n) : (zero n).filter (fun e => C (succ i) ∈ e) = {R i,S (succ i)} := by
  ext e
  simp only [Finset.mem_filter,zero_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨j,rfl⟩ | ⟨j,rfl⟩,hm⟩
    · exact Or.inl (congrArg R (succ_inj ((C_mem_R _ _).mp hm)).symm)
    · exact Or.inr (congrArg S ((C_mem_S _ _).mp hm).symm)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨_,rfl⟩,(C_mem_R _ _).mpr rfl⟩
    · exact ⟨Or.inr ⟨_,rfl⟩,(C_mem_S _ _).mpr rfl⟩

lemma zero_sub_all : zero n ⊆ allEdges n := fun _ h => (zero_sound h).1

lemma link_net {x : Bits n} {f : Edge n → ℕ}
    (hs : ∀ e ∈ allEdges n, e ∉ zero n → f e = 0)
    (v : V n) (i j : I n)
    (hl : (zero n).filter (fun e => v ∈ e) = {R i,S j})
    (hi : i.1 = j.1) :
    (∑ e ∈ (allEdges n).filter (fun e => v ∈ e),net x f e) = 0 ↔ f (R i) = f (S j) := by
  have hh : (∑ e ∈ (zero n).filter (fun e => v ∈ e),net x f e) =
      ∑ e ∈ (allEdges n).filter (fun e => v ∈ e),net x f e := by
    apply sum_subset (filter_subset_filter _ zero_sub_all)
    intro e he hn
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    have hz := hs e h1 (fun h => hn (mem_filter.mpr ⟨h,h2⟩))
    simp [net,hz]
  rw [← hh,hl,sum_insert (by simp [R_ne_S]),sum_singleton]
  cases hx : x j.1 <;> simp [net,hi,hx] <;> omega

lemma balanced_iff {x : Bits n} {f : Edge n → ℕ}
    (hs : ∀ e ∈ allEdges n, e ∉ zero n → f e = 0) :
    balanced x f ↔ ∃ m : Fin n.q → ℕ, ∀ i : I n, f (R i) = m i.1 ∧ f (S i) = m i.1 := by
  constructor
  · intro h
    have ha (i : I n) := (link_net (x := x) hs (A i) i i (links_A i) rfl).mp (h _)
    have hb (i : I n) := (link_net (x := x) hs (B (succ i)) (succ i) i (links_B i) rfl).mp (h _)
    have hc := cyclic_constant (fun i => f (R i)) (fun i => (hb i).trans (ha i).symm)
    exact ⟨fun j => f (R (n := n) ⟨j,0⟩),fun i => ⟨hc i,(ha i).symm.trans (hc i)⟩⟩
  · rintro ⟨m,hm⟩ ⟨a,i⟩
    fin_cases a
    · exact (link_net hs (A i) i i (links_A i) rfl).mpr ((hm i).1.trans (hm i).2.symm)
    · have ht := (link_net (x := x) hs (B (succ (prev i))) _ _ (links_B (prev i)) rfl).mpr
        ((hm (succ (prev i))).1.trans (hm (prev i)).2.symm)
      rw [succ_prev] at ht
      exact ht
    · have ht := (link_net (x := x) hs (C (succ (prev i))) _ _ (links_C (prev i)) rfl).mpr
        ((hm (prev i)).1.trans (hm (succ (prev i))).2.symm)
      rw [succ_prev] at ht
      exact ht

lemma mass_both (f : Edge n → ℕ) (m : Fin n.q → ℕ)
    (hs : ∀ e ∈ allEdges n, e ∉ zero n → f e = 0)
    (g : Edge n → ℕ)
    (hg : ∀ e, f e = 0 → g e = 0)
    (hr : ∀ i : I n, g (R i) + g (S i) = m i.1) :
    (∑ e ∈ allEdges n, g e) = ∑ j, (n.r j + 3) * m j := by
  rw [← sum_subset zero_sub_all (fun e he hn => hg e (hs e he hn)),
    zero,sum_union red_not_blue,red,blue,sum_image R_inj.injOn,sum_image S_inj.injOn,
    ← sum_add_distrib]
  simp only [hr]
  rw [show (univ : Finset (I n)) = univ.sigma (fun j => (univ : Finset (Fin (n.r j + 3)))) by ext; simp]
  rw [Finset.sum_sigma]
  simp

def multiplicity (m : Fin n.q → ℕ) (e : Edge n) : ℕ :=
  if e ∈ zero n then ∑ i : I n, if A i ∈ e then m i.1 else 0 else 0

lemma mult_exact (m : Fin n.q → ℕ) (i : I n) :
    multiplicity m (R i) = m i.1 ∧ multiplicity m (S i) = m i.1 := by
  have hr : R i ∈ zero n := zero_mem.mpr (Or.inl ⟨i,rfl⟩)
  have hs : S i ∈ zero n := zero_mem.mpr (Or.inr ⟨i,rfl⟩)
  simp [multiplicity,hr,hs]

theorem cancellation_orders (x : Bits n) (distinct : Bool) (t : ℕ) :
    trade x distinct t ↔ ∃ m : Fin n.q → ℕ,
      (distinct = true → ∀ j, m j ≤ 1) ∧ (∑ j, (n.r j + 3) * m j) = t := by
  constructor
  · rintro ⟨f,hb,h1,_,hd⟩
    have hs := forced_support hb
    obtain ⟨m,hm⟩ := (balanced_iff hs).mp hb
    refine ⟨m,?_,?_⟩
    · intro h j
      let i : I n := ⟨j,0⟩
      exact (hm i).1 ▸ hd h (R i) ((allEdges_iff_card _).mpr (R_card i))
    · refine Eq.trans ?_ h1
      symm
      apply mass_both f m hs
      · intro e he; simp [he]
      · intro i
        cases hc : x i.1 <;> simp [hc,(hm i).1,(hm i).2]
  · rintro ⟨m,hd,ht⟩
    let f := multiplicity (n := n) m
    have hs : ∀ e ∈ allEdges n, e ∉ zero n → f e = 0 := by
      intro e _ hn; simp [f,multiplicity,hn]
    have hm : ∀ i : I n, f (R i) = m i.1 ∧ f (S i) = m i.1 := mult_exact m
    refine ⟨f,(balanced_iff hs).mpr ⟨m,hm⟩,?_,?_,?_⟩
    · rw [← ht]
      apply mass_both f m hs
      · intro e he; simp [he]
      · intro i
        cases hc : x i.1 <;> simp [hc,(hm i).1,(hm i).2]
    · rw [← ht]
      apply mass_both f m hs
      · intro e he; simp [he]
      · intro i
        cases hc : x i.1 <;> simp [hc,(hm i).1,(hm i).2]
    · intro h e he
      by_cases hz : e ∈ zero n
      · rcases zero_mem.mp hz with ⟨i,rfl⟩ | ⟨i,rfl⟩
        · rw [(hm i).1]; exact hd h i.1
        · rw [(hm i).2]; exact hd h i.1
      · rw [hs _ he hz]; omega

end HyperCycles

