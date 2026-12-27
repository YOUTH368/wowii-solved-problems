/- SPDX-License-Identifier: MIT -/
import RawOptimizerBridge
import ActualTypedFamily

namespace GraphDeletionBridge
open GlobalTypedBridge CertifiedDeletion
variable {V : Type} [BEq V] [LawfulBEq V] [DecidableEq V]

def actualFamilyFor (G : V→V→Bool) (vs S : List V) : Nat→TypedComponent S.length :=
  actualTypedFamily G S (components G (survivors vs S))

omit [LawfulBEq V] [DecidableEq V] in
theorem actualFamilyFor_valid (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs : List V) (t : Nat) : FamilyValid G vs t (actualFamilyFor G vs) := by
  intro S _ _ _
  dsimp only
  intro j hj
  exact actualTypedFamily_valid G sym S (components G (survivors vs S)) j (List.mem_range.mp hj)

/-- End-to-end feasible-modulator search, finite type construction,
exact executable count-flow table and DP, and inverse raw vertex order.
Uses the bounded-reference integer-count solver, not an FPT solver. -/
def rawActualOptimize (G : V→V→Bool) (vs : List V) (t k : Nat) (typeB : Bool) : Option (List V) :=
  match vs with
  | []=>some []
  | v::_rs=>rawRecognizeOptimize v G vs t k typeB (actualFamilyFor G vs)

theorem rawActualOptimize_correct (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs : List V) (t k : Nat) (typeB : Bool) (hn : vs.Nodup)
    (order : List V) (h : rawActualOptimize G vs t k typeB=some order) :
    vs.Perm order ∧ ∀ ys,vs.Perm ys → rawCost G typeB [] order≤rawCost G typeB [] ys := by
  cases vs with
  | nil=>
    simp [rawActualOptimize] at h
    subst order
    refine ⟨List.Perm.nil,?_⟩
    intro ys hy
    have he := hy.nil_eq
    subst ys
    exact Nat.le_refl _
  | cons v rs=>
    exact rawRecognizeOptimize_correct v G sym (v::rs) t k typeB
      (actualFamilyFor G (v::rs)) hn (actualFamilyFor_valid G sym _ t) order h

theorem rawActualOptimize_failure_iff (G : V→V→Bool) (sym : ∀ u v,G u v=G v u)
    (vs : List V) (t k : Nat) (typeB : Bool) (hn : vs.Nodup) :
    rawActualOptimize G vs t k typeB=none ↔
      ¬ ∃ S : List V,S.Nodup ∧ S⊆vs ∧ S.length≤k ∧ GoodComponents G t (survivors vs S) := by
  cases vs with
  | nil=>
    constructor
    · intro h;contradiction
    · intro h
      exfalso
      apply h
      refine ⟨[],by simp,by simp,by simp,?_⟩
      intro C r hC
      have H := hC.2.1 hC.1
      contradiction
  | cons v rs=>
    exact rawRecognizeOptimize_failure_iff v G sym (v::rs) t k typeB
      (actualFamilyFor G (v::rs)) hn (actualFamilyFor_valid G sym _ t)

#print axioms actualFamilyFor_valid
#print axioms rawActualOptimize_correct
#print axioms rawActualOptimize_failure_iff
end GraphDeletionBridge
