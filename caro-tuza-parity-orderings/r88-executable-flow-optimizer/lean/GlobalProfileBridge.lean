/- SPDX-License-Identifier: MIT -/
import LocalEmbeddingBridge
import ActualRowMin
import ComponentVectorDP
import ActualGlobalOptimizer

namespace GlobalTypedBridge
open ComponentOrderCost ParityAutomaton SixSignatureDP

def cutComponentFlag (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (j : Nat) (pre xs : List Vertex) (v : Vertex) : Flag :=
  match v with
  | .cover u => summary
      (maskCount (adj B A C (.cover u)) (inComponent j) (pre++beforeAt v xs))
      (maskCount (adj B A C (.cover u)) (inComponent j) (afterAt v xs))
  | .outside _ _ => summary 0 0

theorem componentProfile_cutFlags
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (j : Nat) (pre xs : List Vertex) (hn : xs.Nodup) :
    profileFlags (componentCoverProfile B A C lab j pre xs) =
      (xs.filter isCover).map (cutComponentFlag B A C j pre xs) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have htail : (xs.filter isCover).map (cutComponentFlag B A C j pre (x::xs)) =
        (xs.filter isCover).map (cutComponentFlag B A C j (pre++[x]) xs) := by
      apply List.map_congr_left
      intro v hv
      have hne : x≠v := fun h => hn'.1 (h.symm ▸ (List.mem_filter.mp hv).1)
      cases v with
      | outside => rfl
      | cover u => simp [cutComponentFlag,beforeAt,afterAt,hne,List.append_assoc]
    cases x with
    | outside i u =>
      simp only [componentCoverProfile,List.filter_cons,isCover,Bool.false_eq_true,if_false]
      rw [htail,← ih _ hn'.2]
    | cover u =>
      simp only [componentCoverProfile,List.filter_cons,isCover,if_true]
      unfold profileFlags
      simp only [List.map_cons,Function.comp_apply]
      rw [flagFromSignature_exact,htail,← ih _ hn'.2]
      simp [cutComponentFlag,beforeAt,afterAt]
      rfl

/-- Convert the locally recorded actual cover profile to exactly the
six-valued vector used by the global DP, in the actual common cover order. -/
theorem componentProfile_vector
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (j : Nat) (xs : List Vertex) (hn : xs.Nodup)
    (cv : List Vertex) (hcv : xs.filter isCover=cv) :
    profileFlags (componentCoverProfile B A C lab j [] xs) =
      componentVector B A C cv j xs := by
  rw [componentProfile_cutFlags B A C lab j [] xs hn,hcv]
  apply List.map_congr_left
  intro v hv
  cases v <;> rfl

/-- A local physical order in an embedded vertex model gives exactly the
cost and signature expected by the tagged global reference DP. -/
theorem embedded_profile_entry {α : Type} (emb : α → Vertex)
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (lab : Vertex → Nat) (charge cover : Nat → Bool) (typeB : Bool)
    (j : Nat) (cv : List Vertex) (loc : List α)
    (hnd : (loc.map emb).Nodup)
    (hlocal : ∀ v∈loc.map emb, localView j v=true)
    (hcv : (loc.map emb).filter isCover=cv)
    (hc : ∀ v, localView j v = true → charge (lab v) = inComponent j v)
    (hcover : ∀ v, localView j v = true → cover (lab v) = isCover v) :
    let physAdj := fun u w => adj B A C (emb u) (emb w)
    let prof := physicalCoverProfile (lab ∘ emb) physAdj cover [] loc
    let cost := physicalObjective charge typeB physAdj (lab ∘ emb) [] loc
    (makeLocalEntry B A C typeB cv j (loc.map emb)).signature = profileFlags prof ∧
      (makeLocalEntry B A C typeB cv j (loc.map emb)).cost = cost := by
  have he : loc.map emb = (loc.map emb).filter (localView j) :=
    (List.filter_eq_self.mpr hlocal).symm
  obtain ⟨hcost,hprof⟩ := physical_projection_embed emb B A C lab charge cover
    typeB j (loc.map emb) loc he hc hcover
  constructor
  · dsimp [ComponentOrderCost.makeLocalEntry]
    rw [← componentProfile_vector B A C lab j _ hnd cv hcv,hprof]
  · exact hcost

#print axioms componentProfile_cutFlags
#print axioms componentProfile_vector
#print axioms embedded_profile_entry
end GlobalTypedBridge
