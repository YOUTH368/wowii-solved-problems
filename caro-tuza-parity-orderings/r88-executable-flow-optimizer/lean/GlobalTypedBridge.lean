import CoverNeighbourCounts
import PhysicalCover

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton

theorem numeric_defect_eq (typeB : Bool) (a b : Nat) :
    (if numericDefect typeB a b then 1 else 0) = defect typeB a b := by
  by_cases h : a=0 <;> by_cases hp : a%2=0 <;> by_cases hb : b=0 <;>
    cases typeB <;> simp [numericDefect,defect,h,hp,hb]

theorem selected_physical_charge
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (charge : Nat → Bool) (typeB : Bool)
    (j : Nat) (v : Vertex) (before after : List Vertex)
    (hc : charge (lab v) = inComponent j v) :
    (if inComponent j v then cost B A C typeB v before after else 0) =
    physicalCharge charge typeB (adj B A C) lab before after v := by
  unfold physicalCharge cost
  rw [hc]
  cases h : inComponent j v
  · simp
  · simp only [if_true, Bool.true_and]
    exact (numeric_defect_eq typeB _ _).symm

theorem selected_physical_objective
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (charge : Nat → Bool) (typeB : Bool)
    (j : Nat) (before after : List Vertex)
    (hc : ∀ v ∈ after, charge (lab v) = inComponent j v) :
    selectedCost B A C typeB j before after =
    physicalObjective charge typeB (adj B A C) lab before after := by
  induction after generalizing before with
  | nil => rfl
  | cons v vs ih =>
    rw [selectedCost,physicalObjective,
      selected_physical_charge B A C lab charge typeB j v before vs (hc v List.mem_cons_self),
      ih _ (fun v hv => hc v (List.mem_cons_of_mem _ hv))]

theorem projected_physical_objective
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (charge : Nat → Bool) (typeB : Bool)
    (j : Nat) (before after : List Vertex)
    (hc : ∀ v, localView j v = true → charge (lab v) = inComponent j v) :
    selectedCost B A C typeB j before after =
    physicalObjective charge typeB (adj B A C) lab
      (before.filter (localView j)) (after.filter (localView j)) := by
  rw [← selectedCost_filter B A C typeB j before after]
  exact selected_physical_objective B A C lab charge typeB j _ _
    (fun v hv => hc v (List.mem_filter.mp hv).2)

theorem local_outside_mask (lab : Vertex → Nat) (cover : Nat → Bool)
    (j : Nat) (u : Vertex)
    (hlocal : localView j u = true)
    (hcover : ∀ v, localView j v = true → cover (lab v) = isCover v) :
    (!(cover (lab u))) = inComponent j u := by
  rw [hcover u hlocal]
  cases u with
  | cover v => rfl
  | outside c v =>
    simpa [localView,inComponent,isCover] using hlocal.symm

theorem projected_cover_count
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (cover : Nat → Bool) (j u : Nat)
    (xs : List Vertex)
    (hcover : ∀ v, localView j v = true → cover (lab v) = isCover v) :
    (xs.filter (localView j)).countP
      (physicalOutsideAdj lab (adj B A C) cover (.cover u)) =
    maskCount (adj B A C (.cover u)) (inComponent j) xs := by
  rw [← component_contribution_local B A C u j xs]
  unfold maskCount
  apply List.countP_congr
  intro v hv
  have hv' := (List.mem_filter.mp hv).2
  unfold physicalOutsideAdj
  rw [local_outside_mask lab cover j v hv' hcover]
  rw [Bool.and_comm]

def componentCoverProfile
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (j : Nat) (before : List Vertex) :
    List Vertex → CoverProfile
  | [] => []
  | v::vs =>
    let rest := componentCoverProfile B A C lab j (before++[v]) vs
    match v with
    | .cover u =>
      (lab (.cover u),numericSignature
        (maskCount (adj B A C (.cover u)) (inComponent j) before)
        (maskCount (adj B A C (.cover u)) (inComponent j) vs)) :: rest
    | .outside _ _ => rest

theorem component_profile_projected
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (cover : Nat → Bool) (j : Nat)
    (before after : List Vertex)
    (hcover : ∀ v, localView j v = true → cover (lab v) = isCover v) :
    componentCoverProfile B A C lab j before after =
    physicalCoverProfile lab (adj B A C) cover
      (before.filter (localView j)) (after.filter (localView j)) := by
  induction after generalizing before with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | cover u =>
      have h : cover (lab (.cover u)) = true := hcover _ rfl
      simp only [componentCoverProfile,List.filter_cons,localView,if_true,physicalCoverProfile,h]
      rw [projected_cover_count B A C lab cover j u before hcover,
        projected_cover_count B A C lab cover j u vs hcover]
      congr 1
      have hh := ih (before++[Vertex.cover u])
      rw [List.filter_append] at hh
      exact hh
    | outside c u =>
      by_cases hc : c=j
      · subst c
        have h : cover (lab (.outside j u)) = false := hcover _ (by simp [localView])
        simp only [componentCoverProfile,List.filter_cons,localView,beq_self_eq_true,if_true,
          physicalCoverProfile,h,Bool.false_eq_true,if_false]
        simpa [List.filter_append,localView] using ih (before++[Vertex.outside j u])
      · have h : (c==j)=false := by simp [hc]
        simp only [componentCoverProfile,List.filter_cons,localView,h,Bool.false_eq_true,if_false]
        simpa [List.filter_append,localView,h] using ih (before++[Vertex.outside c u])

theorem global_physical_decomposition
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Nat → Vertex → Nat) (charge : Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup) (xs : List Vertex)
    (hm : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids)
    (hc : ∀ j v, localView j v = true → charge j (lab j v) = inComponent j v) :
    maskCost B A C typeB (fun _ => true) [] xs =
      maskCost B A C typeB isCover [] xs +
        (ids.map (fun j => physicalObjective (charge j) typeB (adj B A C) (lab j)
          [] (xs.filter (localView j)))).sum := by
  rw [exact_component_decomposition B A C typeB ids hn xs hm]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact selected_physical_objective B A C (lab j) (charge j) typeB j [] _
    (fun v hv => hc j v (List.mem_filter.mp hv).2)

#print axioms numeric_defect_eq
#print axioms selected_physical_charge
#print axioms selected_physical_objective
#print axioms projected_physical_objective
#print axioms local_outside_mask
#print axioms projected_cover_count
#print axioms component_profile_projected
#print axioms global_physical_decomposition
end GlobalTypedBridge
