import HyperCube

noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}

/-- Reflexive version of the switch graph pulled back through the exact fiber equivalence. -/
def edgeStep (b : ℕ) (x z : Bits n) : Prop := (graph x \ graph z).card ≤ b

def Heavy (n : Cycles) (b : ℕ) := {j : Fin n.q // b < n.r j + 3}
def heavyPart (b : ℕ) (x : Bits n) (j : Heavy n b) := x j.val

lemma cost_coordinate (x z : Bits n) (j : Fin n.q) (h : x j ≠ z j) :
    n.r j + 3 ≤ cost x z := by
  have hh := Finset.single_le_sum (f := fun i => if x i = z i then 0 else n.r i + 3)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  simpa [h, cost] using hh

lemma step_heavy {x z : Bits n} {b : ℕ} (h : edgeStep b x z) :
    heavyPart b x = heavyPart b z := by
  rw [edgeStep,exact_cost] at h
  funext j
  by_contra h'
  exact (not_le_of_gt j.property) (le_trans (cost_coordinate x z j.val h') h)

theorem path_iff (x z : Bits n) (b : ℕ) :
    Relation.ReflTransGen (edgeStep b) x z ↔ heavyPart b x = heavyPart b z := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step_heavy h)
  intro h
  suffices ∀ t : Finset (Fin n.q), Relation.ReflTransGen (edgeStep b) x
      (fun j => if j ∈ t then z j else x j) by simpa using this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (edgeStep b) x x)
  | @insert j t hj ih =>
    apply Relation.ReflTransGen.tail ih
    rw [edgeStep,exact_cost,cost,Finset.sum_eq_single j]
    · simp only [mem_insert_self, if_true, if_neg hj]
      split
      · exact Nat.zero_le _
      · by_contra! hb
        exact ‹x j ≠ z j› (congrFun h ⟨j,hb⟩)
    · intro i _ hne
      simp [mem_insert,hne]
    · simp

def connectedSetoid (n : Cycles) (b : ℕ) : Setoid (Bits n) where
  r := Relation.ReflTransGen (edgeStep b)
  iseqv := by
    refine ⟨fun _ => .refl,?_,?_⟩
    · intro x z h
      exact (path_iff z x b).mpr ((path_iff x z b).mp h).symm
    · intro x y z h h'
      exact h.trans h'

def componentsEquiv (n : Cycles) (b : ℕ) :
    Quotient (connectedSetoid n b) ≃ (Heavy n b → Bool) := by
  let extn : (Heavy n b → Bool) → Bits n :=
    fun h j => if hj : b < n.r j + 3 then h ⟨j,hj⟩ else false
  have hInv (h : Heavy n b → Bool) : heavyPart b (extn h) = h := by
    funext j
    simp [extn, heavyPart, j.property]
    rfl
  refine {
    toFun := Quotient.lift (heavyPart b) (fun x z h => (path_iff x z b).mp h)
    invFun := fun h => Quotient.mk _ (extn h)
    left_inv := ?_
    right_inv := hInv }
  refine Quotient.ind ?_
  intro x
  exact Quotient.sound ((path_iff _ _ b).mpr (hInv (heavyPart b x)))

theorem count_components (n : Cycles) (b : ℕ) :
    Nat.card (Quotient (connectedSetoid n b)) = 2 ^ Nat.card (Heavy n b) := by
  rw [Nat.card_congr (componentsEquiv n b)]
  unfold Heavy
  simp [Nat.card_eq_fintype_card]

end HyperCycles


