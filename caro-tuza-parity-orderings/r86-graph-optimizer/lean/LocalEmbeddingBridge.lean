import GlobalTypedBridge

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton

theorem physicalCharge_map {α β : Type} (emb : α → β)
    (lab : β → Nat) (A : β → β → Bool)
    (C : Nat → Bool) (B : Bool) (v : α) (past future : List α) :
    physicalCharge C B A lab (past.map emb) (future.map emb) (emb v) =
    physicalCharge C B (fun u w => A (emb u) (emb w)) (lab ∘ emb) past future v := by
  simp [physicalCharge,List.countP_map,Function.comp_def]

theorem physicalObjective_map {α β : Type} (emb : α → β)
    (lab : β → Nat) (A : β → β → Bool)
    (C : Nat → Bool) (B : Bool) (past future : List α) :
    physicalObjective C B A lab (past.map emb) (future.map emb) =
    physicalObjective C B (fun u w => A (emb u) (emb w)) (lab ∘ emb) past future := by
  induction future generalizing past with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,physicalObjective,physicalObjective,physicalCharge_map]
    have hh := ih (past ++ [v])
    rw [List.map_append,List.map_cons,List.map_nil] at hh
    rw [hh]

theorem physicalCoverProfile_map {α β : Type} (emb : α → β)
    (lab : β → Nat) (A : β → β → Bool) (isCover : Nat → Bool)
    (past future : List α) :
    physicalCoverProfile lab A isCover (past.map emb) (future.map emb) =
    physicalCoverProfile (lab ∘ emb) (fun u w => A (emb u) (emb w))
      isCover past future := by
  induction future generalizing past with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,physicalCoverProfile,List.countP_map,Function.comp_def,
      physicalOutsideAdj]
    have hh := ih (past ++ [v])
    rw [List.map_append,List.map_cons,List.map_nil] at hh
    rw [hh]
    rfl

/-- Transport the cost and cover profile of a graph projection into any loc
physical vertex model that maps to the actual projected vertex list. -/
theorem physical_projection_embed {α : Type} (emb : α → Vertex)
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (charge cover : Nat → Bool) (typeB : Bool)
    (j : Nat) (global : List Vertex) (loc : List α)
    (he : loc.map emb = global.filter (localView j))
    (hc : ∀ v, localView j v = true → charge (lab v) = inComponent j v)
    (hcover : ∀ v, localView j v = true → cover (lab v) = isCover v) :
    selectedCost B A C typeB j [] global =
      physicalObjective charge typeB (fun u w => adj B A C (emb u) (emb w))
        (lab ∘ emb) [] loc ∧
    componentCoverProfile B A C lab j [] global =
      physicalCoverProfile (lab ∘ emb) (fun u w => adj B A C (emb u) (emb w))
        cover [] loc := by
  constructor
  · rw [projected_physical_objective B A C lab charge typeB j [] global hc,← he]
    exact physicalObjective_map emb lab (adj B A C) charge typeB [] loc
  · rw [component_profile_projected B A C lab cover j [] global hcover,← he]
    exact physicalCoverProfile_map emb lab (adj B A C) cover [] loc

#print axioms physicalCharge_map
#print axioms physicalObjective_map
#print axioms physicalCoverProfile_map
#print axioms physical_projection_embed
end GlobalTypedBridge
