/- SPDX-License-Identifier: MIT -/
import ComponentVectorDP

namespace ComponentOrderCost
open SixSignatureDP

def signatureCost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (v : Vertex) (before after : List Vertex) : Nat :=
  pen v (summary (before.countP (adj B A C v)) (after.countP (adj B A C v)))

theorem outside_signature_preserved (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat) (j u : Nat)
    (before after : List Vertex) :
    signatureCost B A C pen (.outside j u) (before.filter (localView j))
      (after.filter (localView j)) =
    signatureCost B A C pen (.outside j u) before after := by
  unfold signatureCost
  rw [outside_count_preserved, outside_count_preserved]

-- The partial objective sums penalties only at vertices of component j.
def selectedSignatureCost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (j : Nat) (before : List Vertex) : List Vertex → Nat
  | [] => 0
  | v :: after =>
    (if inComponent j v then signatureCost B A C pen v before after else 0)
      + selectedSignatureCost B A C pen j (before ++ [v]) after

theorem selectedSignatureCost_filter (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat) (j : Nat)
    (before after : List Vertex) :
    selectedSignatureCost B A C pen j (before.filter (localView j))
      (after.filter (localView j)) =
    selectedSignatureCost B A C pen j before after := by
  induction after generalizing before with
  | nil => rfl
  | cons v xs ih =>
    cases v with
    | cover u =>
      simp only [List.filter_cons, localView, if_true, selectedSignatureCost,
        inComponent, Bool.false_eq_true, if_false, Nat.zero_add]
      simpa [List.filter_append, List.filter_cons, localView] using ih (before ++ [Vertex.cover u])
    | outside i u =>
      by_cases h : i = j
      · subst i
        simp only [List.filter_cons, localView, beq_self_eq_true, if_true,
          selectedSignatureCost, inComponent]
        rw [outside_signature_preserved]
        congr 1
        simpa [List.filter_append, localView] using ih (before ++ [Vertex.outside j u])
      · have hn : (i == j) = false := by simp [h]
        simp only [List.filter_cons, localView, hn, Bool.false_eq_true,
          if_false, selectedSignatureCost, inComponent, Nat.zero_add]
        have hh := ih (before ++ [Vertex.outside i u])
        simpa [List.filter_append, localView, hn] using hh

theorem same_component_signature_cost (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat) (j : Nat)
    (xs ys : List Vertex)
    (h : xs.filter (localView j) = ys.filter (localView j)) :
    selectedSignatureCost B A C pen j [] xs =
      selectedSignatureCost B A C pen j [] ys := by
  rw [← selectedSignatureCost_filter B A C pen j [] xs,
      ← selectedSignatureCost_filter B A C pen j [] ys, h]

def signatureMaskCost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (p : Vertex → Bool) (before : List Vertex) : List Vertex → Nat
  | [] => 0
  | v :: after =>
    (if p v then signatureCost B A C pen v before after else 0)
      + signatureMaskCost B A C pen p (before ++ [v]) after

theorem selectedSignature_eq_mask (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat) (j : Nat)
    (before after : List Vertex) :
    selectedSignatureCost B A C pen j before after =
      signatureMaskCost B A C pen (inComponent j) before after := by
  induction after generalizing before with
  | nil => rfl
  | cons v xs ih => simp only [selectedSignatureCost, signatureMaskCost, ih]

-- A family of masks with one active mask at every occurrence partitions the penalty.
theorem heterogeneous_partition (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat)
    (masks : List (Vertex → Bool)) (before after : List Vertex)
    (h : ∀ v ∈ after, masks.countP (fun p => p v) = 1) :
    (masks.map (fun p => signatureMaskCost B A C pen p before after)).sum =
      signatureMaskCost B A C pen (fun _ => true) before after := by
  induction after generalizing before with
  | nil =>
    induction masks with
    | nil => rfl
    | cons p ps ih => simp_all [signatureMaskCost]
  | cons v xs ih =>
    simp only [signatureMaskCost, if_true]
    rw [sum_map_add, sum_mask_point, h v List.mem_cons_self, Nat.one_mul]
    rw [ih (before ++ [v]) (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem heterogeneous_decomposition (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat)
    (ids : List Nat) (hn : ids.Nodup) (xs : List Vertex)
    (hm : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids) :
    signatureMaskCost B A C pen (fun _ => true) [] xs =
      signatureMaskCost B A C pen isCover [] xs +
        (ids.map (fun j => selectedSignatureCost B A C pen j []
          (xs.filter (localView j)))).sum := by
  have hp : ∀ v ∈ xs, (isCover :: ids.map inComponent).countP
      (fun p => p v) = 1 := by
    intro v hv
    cases v with
    | cover u => exact cover_masks_count ids u
    | outside j u =>
      have h0 := component_masks_count ids j hn (hm j u hv)
      simpa [List.countP_cons, List.countP_map, Function.comp_def, inComponent,
        isCover] using h0
  rw [← heterogeneous_partition B A C pen _ [] xs hp]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have hh := selectedSignatureCost_filter B A C pen j [] xs
  simp only [List.filter_nil] at hh
  rw [hh, selectedSignature_eq_mask]


#print axioms signatureCost
#print axioms outside_signature_preserved
#print axioms selectedSignatureCost_filter
#print axioms same_component_signature_cost
#print axioms selectedSignature_eq_mask
#print axioms heterogeneous_partition
#print axioms heterogeneous_decomposition
end ComponentOrderCost
