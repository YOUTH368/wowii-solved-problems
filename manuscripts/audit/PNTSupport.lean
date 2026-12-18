-- Adapted from the PrimeNumberTheoremAnd contributors (Apache-2.0).
-- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
-- Source: Mathlib.Algebra.Notation.Support. Lean Architect metadata removed, imports renamed.
-- Only the elementary PNT chain is retained. See PNT-LICENSE.txt.
import Mathlib.Algebra.Notation.Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
