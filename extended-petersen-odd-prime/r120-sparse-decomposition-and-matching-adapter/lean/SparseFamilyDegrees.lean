/- SPDX-License-Identifier: MIT -/
import SparseFamilyBridge

namespace SparseFamilyDegrees
open Finset TranslationDegrees SparseBlockFamily SparseFamilyBridge
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Concrete degree and codegree conditions of the actual translated
support hypergraph. This statement retains all translation occurrences
and gives the precise finite arithmetic constants. -/
theorem degree_certificate {k B:ℕ} {S:Finset (Fin (2*k))}
    (F:Family k S univ B) :
    letI := F.ft; letI := F.dt; letI := F.fi;
    (∀ t,tagDegree F.data.U t=4*k+1) ∧
    (∀ x,pointDegree F.data.U x=2*k) ∧
    (∀ t x,tagPointCodegree F.data.U t x≤8) ∧
    (∀ x y,x≠y→pointCodegree F.data.U x y≤8*B) := by
  let _ := F.ft
  let _ := F.dt
  let _ := F.fi
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    rw [tagDegree_eq,ZMod.card]
  · intro x
    rw [pointDegree_eq,total_support F.data]
  · intro t x
    rw [tagPointCodegree_eq]
    exact F.data.size t
  · intro x y hxy
    exact (pointCodegree_le F.data.U 8 F.data.size x y).trans
      (Nat.mul_le_mul_left _ (F.sparse (y-x) (sub_ne_zero.mpr (Ne.symm hxy))))

/-- The full active sparse family gives the exact deterministic
degree estimates; it does not assert the existence of an A-perfect
packing even after these estimates have been verified. -/
theorem sparse_degree_family (k:ℕ) (hk:2≤k) (S:Finset (Fin (2*k))) (hS:S.card=k)
    (r:ℕ) (hbudget:(4*k+1)*256^r<r.factorial) :
    ∃ F:Family k S univ (12*r+11),
      letI := F.ft; letI := F.dt; letI := F.fi;
      (∀ t,tagDegree F.data.U t=4*k+1) ∧
      (∀ x,pointDegree F.data.U x=2*k) ∧
      (∀ t x,tagPointCodegree F.data.U t x≤8) ∧
      (∀ x y,x≠y→pointCodegree F.data.U x y≤96*r+88) := by
  obtain ⟨F⟩:=full_family k hk S hS r hbudget
  refine ⟨F,?_⟩
  let _ := F.ft
  let _ := F.dt
  let _ := F.fi
  have h := degree_certificate F
  exact ⟨h.1,h.2.1,h.2.2.1,fun x y hxy=>(h.2.2.2 x y hxy).trans (by omega)⟩

#print axioms degree_certificate
#print axioms sparse_degree_family
end SparseFamilyDegrees
