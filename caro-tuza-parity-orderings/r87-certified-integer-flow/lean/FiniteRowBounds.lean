/- SPDX-License-Identifier: MIT -/
import FiniteRowFlow
import ActualRowMin

namespace ParityAutomaton
open SixSignatureDP

def signatureFromFlag (f : Flag) : Signature :=
  (match f.1 with
    | LeftKind.odd => true
    | _ => false,
   match f.1 with
    | LeftKind.zero => true
    | _ => false,
   f.2)

theorem signature_summary (a b : Nat) :
    signatureFromFlag (summary a b) = numericSignature a b := by
  by_cases ha : a=0
  · subst a
    rfl
  · by_cases hp : a%2=0
    · simp [signatureFromFlag,summary,leftKind,numericSignature,ha,hp]
    · have he : a%2=1 := by omega
      simp [signatureFromFlag,summary,leftKind,numericSignature,ha,he]

def candidateProfiles : List Nat → List CoverProfile
  | [] => [[]]
  | a::as => (cross flags (candidateProfiles as)).map (fun p => (a,signatureFromFlag p.1)::p.2)

theorem candidateProfiles_length (labels : List Nat) :
    (candidateProfiles labels).length = 6^labels.length := by
  induction labels with
  | nil => rfl
  | cons a as ih =>
    simp [candidateProfiles,cross_length,flags,ih,Nat.pow_succ,Nat.mul_comm]

/-- Every physical profile occurs in the six-valued profile enumeration,
indexed by the actual cover subsequence. -/
theorem physical_profile_enumerated {α : Type}
    (lab : α → Nat) (A : α → α → Bool) (cover : Nat → Bool)
    (past order : List α) :
    physicalCoverProfile lab A cover past order ∈
      candidateProfiles ((order.filter (cover ∘ lab)).map lab) := by
  induction order generalizing past with
  | nil => simp [physicalCoverProfile,candidateProfiles]
  | cons v vs ih =>
    by_cases h : cover (lab v)=true
    · simp only [physicalCoverProfile,h,if_true,List.filter_cons,Function.comp_def,List.map_cons,candidateProfiles]
      apply List.mem_map.mpr
      let z := summary (past.countP (physicalOutsideAdj lab A cover v))
        (vs.countP (physicalOutsideAdj lab A cover v))
      refine ⟨(z,physicalCoverProfile lab A cover (past++[v]) vs),?_,?_⟩
      · exact (cross_mem _ _ _ _).mpr ⟨flag_member z,ih _⟩
      · simp [z,signature_summary]
    · simp only [physicalCoverProfile,h,List.filter_cons,Function.comp_def]
      exact ih _

theorem physical_objective_count_bound {α : Type} (C : Nat → Bool) (B : Bool)
    (A : α → α → Bool) (lab : α → Nat) (past order : List α) :
    physicalObjective C B A lab past order ≤ order.countP (C ∘ lab) := by
  induction order generalizing past with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have hh := ih (past++[v])
    rw [physicalObjective,List.countP_cons]
    have hc : physicalCharge C B A lab past vs v ≤ (if (C ∘ lab) v then 1 else 0) := by
      change physicalCharge C B A lab past vs v ≤ (if C (lab v) then 1 else 0)
      unfold physicalCharge
      cases h : C (lab v) <;> simp <;> split <;> omega
    omega

theorem local_outside_count (k m : Nat) :
    (localVertices k m).countP (fun v => !(localCover v))=m := by
  simp [localVertices,List.countP_append,List.countP_map,Function.comp_def,localCover]

theorem accepted_row_finite_bounds {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y = D (base x) (base y))
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (h : rowAcceptance base B X D typeB desired charge prof) :
    prof ∈ candidateProfiles (desired.map Fin.val) ∧ charge≤m := by
  obtain ⟨order,hperm,hcover,hcost,hprof⟩ :=
    (refined_local_row_iff base B X E D hbase typeB desired charge prof).mp h
  constructor
  · have H := physical_profile_enumerated (refinedLabel base X) (localAdj B X E) (coverLabel k) [] order
    rw [hprof,refined_cover_filter base X order,hcover,mapped_cover_labels base X desired] at H
    exact H
  · have H := physical_objective_count_bound (fun a => !(coverLabel k a)) typeB
      (localAdj B X E) (refinedLabel base X) [] order
    rw [hcost] at H
    have he : (fun a => !(coverLabel k a)) ∘ refinedLabel base X = fun v => !(localCover v) := by
      funext v
      exact congrArg Bool.not (coverLabel_refined base X v)
    rw [he,←hperm.countP_eq _,local_outside_count] at H
    exact H

/-- Precise finite variable and support bounds in the actual refined local
row, where r is the length of the prescribed cover order and n=k+t*2^k. -/
theorem accepted_profile_dimension_bounds {k m t : Nat}
    (base : Fin m → Fin t) (B : Fin k → Fin k → Bool)
    (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile)
    (h : rowAcceptance base B X D typeB desired charge prof) :
    let n := labelBound k t
    let K := neighborLists n (restrictedAdj (coverLabel k) (refinedAdj k t B D))
    let r := desired.length
    (cursorStates n prof.length).length = 6^n*(r+1) ∧
    (allowedArcs n (coverLabel k) K prof).length ≤ 6^n*(r+1)*(2*n) ∧
    (DirectedEuler.allSupports (allowedArcs n (coverLabel k) K prof)).length ≤
      2^(6^n*(r+1)*(2*n)) := by
  have hp := congrArg List.length h.1
  simp only [List.length_map] at hp
  dsimp
  refine ⟨by rw [cursorStates_length,hp],?_,?_⟩
  · have H := allowedArcs_length (labelBound k t) (coverLabel k)
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof
    rwa [hp] at H
  · have H := support_count_bound (labelBound k t) (coverLabel k)
      (neighborLists (labelBound k t) (restrictedAdj (coverLabel k) (refinedAdj k t B D))) prof
    rwa [hp] at H

#print axioms signature_summary
#print axioms candidateProfiles_length
#print axioms physical_profile_enumerated
#print axioms physical_objective_count_bound
#print axioms local_outside_count
#print axioms accepted_row_finite_bounds
#print axioms accepted_profile_dimension_bounds
end ParityAutomaton
