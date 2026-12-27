/- SPDX-License-Identifier: MIT -/
import LocalSignatureCost
import ExactChoiceWitness

namespace ComponentOrderCost
open SixSignatureDP ExactMinPlus

theorem combineKind_assoc (x y z : LeftKind) :
    combineKind (combineKind x y) z = combineKind x (combineKind y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem combineFlag_assoc (x y z : Flag) :
    combineFlag (combineFlag x y) z = combineFlag x (combineFlag y z) := by
  cases x; cases y; cases z
  simp [combineFlag,combineKind_assoc,Bool.and_assoc]

theorem combineFlag_zero_right (x : Flag) : combineFlag x (summary 0 0) = x := by
  rcases x with ⟨x,b⟩
  cases x <;> cases b <;> rfl

theorem foldFlags_acc (x : Flag) (xs : List Flag) :
    xs.foldl combineFlag x = combineFlag x (foldFlags xs) := by
  induction xs generalizing x with
  | nil => exact (combineFlag_zero_right x).symm
  | cons y ys ih =>
    rw [List.foldl_cons,ih,combineFlag_assoc]
    rfl

theorem foldFlags_eq_left (x : Flag) (xs : List Flag) :
    foldFlags (x::xs) = xs.foldl combineFlag x := by
  rw [foldFlags_acc]
  rfl

theorem combineVector_map {α : Type} (xs : List α) (f g : α → Flag) :
    combineVector (xs.map f) (xs.map g) =
      xs.map (fun x => combineFlag (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,combineVector,List.zipWith_cons_cons]
    exact congrArg (combineFlag (f a) (g a) :: ·) ih

theorem foldVector_map {α β : Type} (xs : List α) (ys : List β)
    (f : α → Flag) (g : β → α → Flag) :
    (ys.map (fun y => xs.map (g y))).foldl combineVector (xs.map f) =
      xs.map (fun x => ys.foldl (fun v y => combineFlag v (g y x)) (f x)) := by
  induction ys generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.foldl_cons,combineVector_map,ih]
    rfl

def coverVector (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (cv : List Vertex) : List Flag :=
  cv.map (fun v => match v with
    | .cover u => let x := coverBaseCounts B A C u cv; summary x.1 x.2
    | .outside _ _ => summary 0 0)

def componentVector (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (cv : List Vertex) (j : Nat) (loc : List Vertex) : List Flag :=
  cv.map (fun v => match v with
    | .cover u => let x := componentCounts B A C u j loc; summary x.1 x.2
    | .outside _ _ => summary 0 0)

def vectorPenalty (typeB : Bool) (sig : List Flag) : Nat :=
  (sig.map (penaltyFlag typeB)).sum

/-- The cover cost of the exact local objective agrees with the actual
vector fold used by the min-plus DP. -/
theorem localFlagObjective_vector (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (hcv : ∀ v ∈ cv, isCover v = true) :
    localFlagObjective B A C typeB ids cv loc =
      vectorPenalty typeB
        ((ids.map (fun j => componentVector B A C cv j (loc j))).foldl
          combineVector (coverVector B A C cv)) +
        (ids.map (fun j => selectedCost B A C typeB j [] (loc j))).sum := by
  unfold localFlagObjective vectorPenalty coverVector componentVector
  rw [foldVector_map,List.map_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  cases v with
  | outside =>
    have h := hcv _ hv
    contradiction
  | cover u =>
    unfold coverPenaltyFromProjections
    simp only [Function.comp_apply]
    rw [List.map_cons,foldFlags_eq_left,List.map_map]
    have h : ∀ (xs : List Nat) (x : Flag),
        (xs.map (fun j => summary (componentCounts B A C u j (loc j)).1
          (componentCounts B A C u j (loc j)).2)).foldl combineFlag x =
         xs.foldl (fun z j => combineFlag z (summary (componentCounts B A C u j (loc j)).1
          (componentCounts B A C u j (loc j)).2)) x := by
      intro xs x
      induction xs generalizing x with
      | nil => rfl
      | cons j xs ih => simp only [List.map_cons,List.foldl_cons,ih]
    simpa only [Function.comp_def] using congrArg (penaltyFlag typeB) (h ids (summary (coverBaseCounts B A C u cv).1 (coverBaseCounts B A C u cv).2))

#print axioms combineKind_assoc
#print axioms combineFlag_assoc
#print axioms combineFlag_zero_right
#print axioms foldFlags_acc
#print axioms foldFlags_eq_left
#print axioms combineVector_map
#print axioms foldVector_map
#print axioms localFlagObjective_vector
end ComponentOrderCost
