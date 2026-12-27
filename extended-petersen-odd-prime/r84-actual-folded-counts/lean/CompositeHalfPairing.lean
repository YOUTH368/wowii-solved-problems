import Mathlib

namespace CompositeHalfPairing

def low {h : ℕ} (i : Fin h) : Fin (2*h) :=
  ⟨i.val, by have := i.isLt; omega⟩

def high {h : ℕ} (i : Fin h) : Fin (2*h) :=
  ⟨i.val+h, by have := i.isLt; omega⟩

def block {h : ℕ} (i : Fin h) : Finset (Fin (2*h)) :=
  {low i, high i}

theorem low_ne_high {h : ℕ} (i : Fin h) : low i ≠ high i := by
  intro he
  have hh := i.isLt
  have hv := congrArg Fin.val he
  change i.val = i.val+h at hv
  omega

theorem block_card {h : ℕ} (i : Fin h) : (block i).card = 2 := by
  exact Finset.card_pair_eq_two_iff.mpr (low_ne_high i)

theorem block_pairwise_disjoint {h : ℕ} {i j : Fin h} (hne : i ≠ j) :
    Disjoint (block i) (block j) := by
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  simp only [block, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  have hi := i.isLt
  have hj := j.isLt
  rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj
  · have hh := congrArg Fin.val (hxi.symm.trans hxj)
    change i.val = j.val at hh
    exact hne (Fin.ext hh)
  · have hh := congrArg Fin.val (hxi.symm.trans hxj)
    change i.val = j.val+h at hh
    omega
  · have hh := congrArg Fin.val (hxi.symm.trans hxj)
    change i.val+h = j.val at hh
    omega
  · have hh := congrArg Fin.val (hxi.symm.trans hxj)
    change i.val+h = j.val+h at hh
    exact hne (Fin.ext (by omega))

theorem block_cover {h : ℕ} (x : Fin (2*h)) : ∃ i : Fin h, x ∈ block i := by
  by_cases hx : x.val < h
  · refine ⟨⟨x.val,hx⟩, ?_⟩
    apply Finset.mem_insert_self
  · have hh := x.isLt
    let i : Fin h := ⟨x.val-h, by omega⟩
    refine ⟨i, ?_⟩
    have he : x = high i := by
      apply Fin.ext
      change x.val = x.val-h+h
      omega
    simp [block,he]

theorem block_cover_unique {h : ℕ} (x : Fin (2*h)) : ∃! i : Fin h, x ∈ block i := by
  obtain ⟨i,hi⟩ := block_cover x
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hne
  exact (Finset.disjoint_left.mp (block_pairwise_disjoint hne)) hj hi

/-- No common support can occur at positions separated by h when, for every
support label, every position containing it lies in an interval of length ≤h.
No assumption that supports are singleton is required. -/
theorem support_disjoint {h : ℕ} {α : Type*} [DecidableEq α]
    (support : Fin (2*h) → Finset α) (start len : α → ℕ)
    (hlen : ∀ p, len p ≤ h)
    (hinterval : ∀ x p, p ∈ support x → start p ≤ x.val ∧ x.val < start p + len p)
    (i : Fin h) : Disjoint (support (low i)) (support (high i)) := by
  apply Finset.disjoint_left.mpr
  intro p hp1 hp2
  have h1 := hinterval (low i) p hp1
  have h2 := hinterval (high i) p hp2
  change start p ≤ i.val ∧ i.val < start p + len p at h1
  change start p ≤ i.val+h ∧ i.val+h < start p + len p at h2
  have hh := hlen p
  omega

/-- Complete finite partition with disjoint supports and unique coverage.
The contiguous-support hypothesis will be discharged by arranging the remaining
singleton prime classes consecutively; units have empty support. -/
theorem half_partition {h : ℕ} {α : Type*} [DecidableEq α]
    (support : Fin (2*h) → Finset α) (start len : α → ℕ)
    (hlen : ∀ p, len p ≤ h)
    (hinterval : ∀ x p, p ∈ support x → start p ≤ x.val ∧ x.val < start p + len p) :
    (∀ i : Fin h, (block i).card = 2) ∧
    (∀ i j : Fin h, i ≠ j → Disjoint (block i) (block j)) ∧
    (∀ x : Fin (2*h), ∃! i : Fin h, x ∈ block i) ∧
    (∀ i : Fin h, Disjoint (support (low i)) (support (high i))) := by
  exact ⟨block_card, fun _ _ hne => block_pairwise_disjoint hne,
    block_cover_unique, support_disjoint support start len hlen hinterval⟩

#print axioms low_ne_high
#print axioms block_card
#print axioms block_pairwise_disjoint
#print axioms block_cover
#print axioms block_cover_unique
#print axioms support_disjoint
#print axioms half_partition

end CompositeHalfPairing
