import HyperPatterns
import HyperTable
import HyperWeights
import HyperForce

noncomputable section
namespace HyperPadding
open HyperCycles (Bits V Cycles)
variable {n : Cycles}

def fiberType (u : ℕ) (x : Bits n) :=
  {H : Hyper (V n ⊕ Fin u) // feasible (3+u) (lifted u x) H}

theorem index_bijective (u : ℕ) (x : Bits n) :
    Function.Bijective (fun z : Bits n => (⟨lifted u z,lifted_uniform u z,
      lifted_same_degree u z x⟩ : fiberType u x)) := by
  constructor
  · intro y z h
    have he : lifted u y = lifted u z := congrArg Subtype.val h
    exact lifted_iso _ _ _ (Equiv.refl _) ((rename_id _).trans he)
  · rintro ⟨H,hH⟩
    obtain ⟨z,rfl⟩ := (lifted_fiber_iff _ _ _).mp hH
    exact ⟨z,rfl⟩

theorem realization_count (u : ℕ) (x : Bits n) : Nat.card (fiberType u x) = 2^n.q := by
  unfold fiberType
  rw [← Nat.card_congr (Equiv.ofBijective _ (index_bijective u x)),Nat.card_eq_fintype_card]
  exact bit_count _

theorem number_of_vertices (n : Cycles) (u : ℕ) :
    Fintype.card (V n ⊕ Fin u) = 3 * (∑ j, (n.r j + 3)) + u := by
  rw [Fintype.card_sum,HyperCycles.vertex_card,Fintype.card_fin]

theorem two_realizations (k r : ℕ) (hk : 3 ≤ k) (hr : 3 ≤ r) :
    let c := HyperCycles.one (r-3)
    let u := k-3
    3+u = k ∧ Fintype.card (V c ⊕ Fin u) = 3*r+k-3 ∧
    (∀ x : Bits c, Nat.card (fiberType u x) = 2) ∧
    ∀ x z : Bits c, x ≠ z →
      (lifted u x \ lifted u z).card = r ∧
      (∀ p, rename p (lifted u x) ≠ lifted u z) ∧
      ∀ b, (Relation.ReflTransGen (isoStep u b) x z ↔ r ≤ b) ∧
         (Relation.ReflTransGen (HyperCycles.edgeStep b) x z ↔ r ≤ b) := by
  intro c u
  refine ⟨by unfold u; omega,?_,?_,?_⟩
  · rw [number_of_vertices]
    change 3*(∑ _ : Fin 1, (r-3+3)) + (k-3) = _
    rw [Fin.sum_univ_one]
    omega
  · intro x; rw [realization_count]; rfl
  intro x z hn
  refine ⟨?_,fun p h => hn (lifted_iso _ _ _ p h),?_⟩
  · rw [lifted_exact_cost,HyperCycles.single_cost _ _ _ hn,Nat.sub_add_cancel hr]
  · intro b
    rw [isoStep_eq,HyperCycles.single_path _ _ _ _ hn,Nat.sub_add_cancel hr]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem all_steps (n : Cycles) (u b : ℕ) :
    (@isoStep n u b = @HyperCycles.edgeStep n b) ∧
    ((fun x z : Bits n => (lifted u x \ lifted u z).card ≤ b) = HyperCycles.edgeStep b) ∧
    ((fun x z : Bits n => (HyperCycles.tri x \ HyperCycles.tri z).card ≤ b) =
      HyperCycles.edgeStep b) ∧
    Nat.card (Quotient (HyperCycles.connectedSetoid n b)) = 2^Nat.card (HyperCycles.Heavy n b) := by
  refine ⟨isoStep_eq _ _ _,?_,HyperCycles.tri_step _ _,HyperCycles.count_components _ _⟩
  funext x z
  rw [lifted_exact_cost,HyperCycles.edgeStep,HyperCycles.exact_cost]
end HyperPadding
