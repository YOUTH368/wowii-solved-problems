/- SPDX-License-Identifier: MIT -/
import ComponentAmalgamation

namespace ComponentOrderCost

def beforeAt (v : Vertex) (xs : List Vertex) : List Vertex :=
  xs.takeWhile (fun u => decide (u ≠ v))
def afterAt (v : Vertex) (xs : List Vertex) : List Vertex :=
  (xs.dropWhile (fun u => decide (u ≠ v))).tail

theorem beforeAt_filter (p : Vertex → Bool) (v : Vertex) (xs : List Vertex)
    (hp : p v = true) :
    beforeAt v (xs.filter p) = (beforeAt v xs).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x=v
    · subst x
      simp [beforeAt,hp]
    · cases hx : p x <;> simp [beforeAt,hx,he] at ih ⊢ <;> exact ih

theorem afterAt_filter (p : Vertex → Bool) (v : Vertex) (xs : List Vertex)
    (hp : p v = true) :
    afterAt v (xs.filter p) = (afterAt v xs).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x=v
    · subst x
      simp [afterAt,hp]
    · cases hx : p x <;> simp [afterAt,hx,he] at ih ⊢ <;> exact ih

theorem beforeAt_subset (v : Vertex) (xs : List Vertex) : beforeAt v xs ⊆ xs := by
  induction xs with
  | nil => simp [beforeAt]
  | cons x xs ih =>
    by_cases h : x=v
    · subst x
      simp [beforeAt]
    · have hn : (decide (x ≠ v)) = true := by simp [h]
      intro a ha
      simp only [beforeAt,List.takeWhile_cons,hn,if_true,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ha)

theorem afterAt_subset (v : Vertex) (xs : List Vertex) : afterAt v xs ⊆ xs := by
  induction xs with
  | nil => simp [afterAt]
  | cons x xs ih =>
    by_cases h : x=v
    · subst x
      simp [afterAt]
    · have hn : (decide (x ≠ v)) = true := by simp [h]
      intro a ha
      simp only [afterAt,List.dropWhile_cons,hn,if_true] at ha
      exact List.mem_cons_of_mem _ (ih ha)

/-- Exact cover charge is a sum over the actual cover order with cuts in
the full word. Distinctness ensures each cut is at its unique occurrence. -/
theorem maskCost_cuts (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (p : Vertex → Bool) (pre xs : List Vertex) (hn : xs.Nodup) :
    maskCost B A C typeB p pre xs =
      ((xs.filter p).map (fun v => cost B A C typeB v
        (pre ++ beforeAt v xs) (afterAt v xs))).sum := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have htail : ((xs.filter p).map (fun v =>
        cost B A C typeB v (pre ++ beforeAt v (x::xs)) (afterAt v (x::xs)))).sum =
        ((xs.filter p).map (fun v =>
        cost B A C typeB v ((pre ++ [x]) ++ beforeAt v xs) (afterAt v xs))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      have hne : x ≠ v := by
        intro h
        exact hn'.1 (h.symm ▸ (List.mem_filter.mp hv).1)
      simp [beforeAt,afterAt,hne,List.append_assoc]
    cases hp : p x
    · simp only [maskCost,hp,Bool.false_eq_true,if_false,Nat.zero_add,List.filter_cons]
      rw [ih _ hn'.2,htail]
    · simp only [maskCost,hp,if_true,List.filter_cons,List.map_cons,List.sum_cons]
      rw [ih _ hn'.2,htail]
      simp [beforeAt,afterAt]

theorem same_projection_cover_vertex_cost
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup) (xs ys : List Vertex)
    (hx : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids)
    (hy : ∀ j u, Vertex.outside j u ∈ ys → j ∈ ids)
    (hcover : xs.filter isCover = ys.filter isCover)
    (hlocal : ∀ j ∈ ids, xs.filter (localView j) = ys.filter (localView j))
    (u : Nat) :
    cost B A C typeB (.cover u) (beforeAt (.cover u) xs) (afterAt (.cover u) xs) =
    cost B A C typeB (.cover u) (beforeAt (.cover u) ys) (afterAt (.cover u) ys) := by
  have hcb : (beforeAt (.cover u) xs).filter isCover = (beforeAt (.cover u) ys).filter isCover := by
    rw [← beforeAt_filter isCover _ _ rfl,← beforeAt_filter isCover _ _ rfl,hcover]
  have hca : (afterAt (.cover u) xs).filter isCover = (afterAt (.cover u) ys).filter isCover := by
    rw [← afterAt_filter isCover _ _ rfl,← afterAt_filter isCover _ _ rfl,hcover]
  have hlb : ∀ j ∈ ids, (beforeAt (.cover u) xs).filter (localView j) =
      (beforeAt (.cover u) ys).filter (localView j) := by
    intro j hj
    rw [← beforeAt_filter (localView j) _ _ rfl,← beforeAt_filter (localView j) _ _ rfl,hlocal j hj]
  have hla : ∀ j ∈ ids, (afterAt (.cover u) xs).filter (localView j) =
      (afterAt (.cover u) ys).filter (localView j) := by
    intro j hj
    rw [← afterAt_filter (localView j) _ _ rfl,← afterAt_filter (localView j) _ _ rfl,hlocal j hj]
  rw [cover_cost_local_formula B A C typeB u ids hn _ _
    (fun j a h => hx j a (beforeAt_subset _ _ h))
    (fun j a h => hx j a (afterAt_subset _ _ h)),
    cover_cost_local_formula B A C typeB u ids hn _ _
    (fun j a h => hy j a (beforeAt_subset _ _ h))
    (fun j a h => hy j a (afterAt_subset _ _ h)),
    hcb,hca]
  have h1 : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
        ((beforeAt (.cover u) xs).filter (localView j))) =
      ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
        ((beforeAt (.cover u) ys).filter (localView j))) := by
    apply List.map_congr_left
    intro j hj
    rw [hlb j hj]
  have h2 : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
        ((afterAt (.cover u) xs).filter (localView j))) =
      ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
        ((afterAt (.cover u) ys).filter (localView j))) := by
    apply List.map_congr_left
    intro j hj
    rw [hla j hj]
  rw [h1,h2]

/-- The *entire* parity objective is independent of interleaving once
the component orders and common cover order are fixed. -/
theorem same_projections_same_total_cost
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup) (xs ys : List Vertex)
    (hnx : xs.Nodup) (hny : ys.Nodup)
    (hx : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids)
    (hy : ∀ j u, Vertex.outside j u ∈ ys → j ∈ ids)
    (hcover : xs.filter isCover = ys.filter isCover)
    (hlocal : ∀ j ∈ ids, xs.filter (localView j) = ys.filter (localView j)) :
    maskCost B A C typeB (fun _ => true) [] xs =
    maskCost B A C typeB (fun _ => true) [] ys := by
  rw [exact_component_decomposition B A C typeB ids hn xs hx,
    exact_component_decomposition B A C typeB ids hn ys hy]
  have hl : ids.map (fun j => selectedCost B A C typeB j [] (xs.filter (localView j))) =
    ids.map (fun j => selectedCost B A C typeB j [] (ys.filter (localView j))) := by
    apply List.map_congr_left
    intro j hj
    rw [hlocal j hj]
  rw [hl]
  congr 1
  rw [maskCost_cuts B A C typeB isCover [] xs hnx,
    maskCost_cuts B A C typeB isCover [] ys hny]
  simp only [List.nil_append]
  rw [← hcover]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have hcv := (List.mem_filter.mp hv).2
  cases v with
  | outside => contradiction
  | cover u =>
    exact same_projection_cover_vertex_cost B A C typeB ids hn xs ys hx hy hcover hlocal u

#print axioms beforeAt_filter
#print axioms afterAt_filter
#print axioms beforeAt_subset
#print axioms afterAt_subset
#print axioms maskCost_cuts
#print axioms same_projection_cover_vertex_cost
#print axioms same_projections_same_total_cost
end ComponentOrderCost
