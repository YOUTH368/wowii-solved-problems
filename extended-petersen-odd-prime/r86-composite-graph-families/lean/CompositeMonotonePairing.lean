import Mathlib

namespace CompositeMonotonePairing

def low {h : ℕ} (i : Fin h) : Fin (2*h) :=
  ⟨i.val, by have := i.isLt; omega⟩

def high {h : ℕ} (i : Fin h) : Fin (2*h) :=
  ⟨i.val+h, by have := i.isLt; omega⟩

/-- A sorted label sequence of 2h elements, with at most h occurrences of
each label, has distinct labels at every opposite-position pair. In contrast
to the interval theorem, no interval starts or lengths are supplied. -/
theorem sorted_labels_separate {h : ℕ} {β : Type*} [LinearOrder β]
    (label : Fin (2*h) → β) (hmono : Monotone label)
    (hcount : ∀ b : β, ((Finset.univ : Finset (Fin (2*h))).filter
      (fun x => label x=b)).card ≤ h) (i : Fin h) :
    label (low i) ≠ label (high i) := by
  classical
  intro he
  let fiber : Finset (Fin (2*h)) :=
    Finset.univ.filter (fun x => label x=label (low i))
  let step : Fin (h+1) → Fin (2*h) := fun j =>
    ⟨i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
  have hmem (j : Fin (h+1)) : step j ∈ fiber := by
    have hj := j.isLt
    have hl : low i ≤ step j := by change i.val ≤ i.val+j.val; omega
    have hh : step j ≤ high i := by change i.val+j.val ≤ i.val+h; omega
    have h1 := hmono hl
    have h2 := hmono hh
    rw [← he] at h2
    have hEq : label (step j) = label (low i) := le_antisymm h2 h1
    simp [fiber,hEq]
  let f : Fin (h+1) → {x // x ∈ fiber} := fun j => ⟨step j,hmem j⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv := congrArg (fun z : {x // x ∈ fiber} => z.val.val) hab
    change i.val+a.val = i.val+b.val at hv
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  have hc := hcount (label (low i))
  change fiber.card ≤ h at hc
  omega

#print axioms sorted_labels_separate

end CompositeMonotonePairing
