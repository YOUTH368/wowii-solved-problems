import ComponentOrderCost

namespace ComponentOrderCost

def maskCount (q p : Vertex → Bool) (xs : List Vertex) : Nat :=
  xs.countP (fun v => p v && q v)

theorem count_mask_point (masks : List (Vertex → Bool)) (q : Vertex → Bool)
    (v : Vertex) :
    (masks.map (fun p => if p v && q v then 1 else 0)).sum =
      if q v then masks.countP (fun p => p v) else 0 := by
  cases h : q v
  · induction masks with
    | nil => rfl
    | cons p ps ih => simp_all
  · simpa [h] using sum_mask_point masks v 1

theorem exact_partition_neighbours (q : Vertex → Bool) (masks : List (Vertex → Bool))
    (xs : List Vertex)
    (h : ∀ v ∈ xs, masks.countP (fun p => p v) = 1) :
    (masks.map (fun p => maskCount q p xs)).sum = xs.countP q := by
  induction xs with
  | nil =>
    induction masks with
    | nil => rfl
    | cons a as ih => simp_all [maskCount]
  | cons v vs ih =>
    simp only [maskCount, List.countP_cons]
    rw [sum_map_add, count_mask_point, h v List.mem_cons_self]
    have hh := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    unfold maskCount at hh
    rw [hh]

theorem component_id_masks_exact (ids : List Nat) (hn : ids.Nodup)
    (xs : List Vertex)
    (hm : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids) :
    ∀ v ∈ xs, (isCover :: ids.map inComponent).countP (fun p => p v) = 1 := by
  intro v hv
  cases v with
  | cover u => exact cover_masks_count ids u
  | outside j u =>
    have h0 := component_masks_count ids j hn (hm j u hv)
    simpa [List.countP_cons, List.countP_map, Function.comp_def, inComponent,
        isCover] using h0

theorem exact_cover_neighbours (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (u : Nat)
    (ids : List Nat) (hn : ids.Nodup) (xs : List Vertex)
    (hm : ∀ j v, Vertex.outside j v ∈ xs → j ∈ ids) :
    xs.countP (adj B A C (.cover u)) =
      maskCount (adj B A C (.cover u)) isCover xs +
      (ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j) xs)).sum := by
  rw [← exact_partition_neighbours _ _ xs (component_id_masks_exact ids hn xs hm)]
  simp [Function.comp_def]

theorem mask_count_filter (p q r : Vertex → Bool) (xs : List Vertex)
    (h : ∀ v, p v = true → r v = true) :
    maskCount q p (xs.filter r) = maskCount q p xs := by
  unfold maskCount
  apply count_preserved
  intro v hv
  simp only [Bool.and_eq_true] at hv
  exact h v hv.1

theorem component_contribution_local (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (u j : Nat) (xs : List Vertex) :
    maskCount (adj B A C (.cover u)) (inComponent j) (xs.filter (localView j)) =
      maskCount (adj B A C (.cover u)) (inComponent j) xs := by
  apply mask_count_filter
  intro v hv
  cases v with
  | cover => contradiction
  | outside c w => exact hv

theorem cover_contribution_local (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (u : Nat) (xs : List Vertex) :
    maskCount (adj B A C (.cover u)) isCover (xs.filter isCover) =
      maskCount (adj B A C (.cover u)) isCover xs := by
  apply mask_count_filter
  intro v hv
  exact hv

/-- Cover-vertex penalty using precisely the sum of counts across all local views.
    It does not assume uniform cover adjacency within components. -/
theorem cover_cost_local_formula (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool) (u : Nat)
    (ids : List Nat) (hn : ids.Nodup) (xs ys : List Vertex)
    (hx : ∀ j v, Vertex.outside j v ∈ xs → j ∈ ids)
    (hy : ∀ j v, Vertex.outside j v ∈ ys → j ∈ ids) :
    cost B A C typeB (.cover u) xs ys =
      defect typeB
        (maskCount (adj B A C (.cover u)) isCover (xs.filter isCover) +
        (ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
          (xs.filter (localView j)))).sum)
        (maskCount (adj B A C (.cover u)) isCover (ys.filter isCover) +
        (ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
          (ys.filter (localView j)))).sum) := by
  unfold cost
  simp only [cover_contribution_local, component_contribution_local]
  rw [exact_cover_neighbours B A C u ids hn xs hx,
      exact_cover_neighbours B A C u ids hn ys hy]

#print axioms count_mask_point
#print axioms exact_partition_neighbours
#print axioms component_id_masks_exact
#print axioms exact_cover_neighbours
#print axioms mask_count_filter
#print axioms component_contribution_local
#print axioms cover_contribution_local
#print axioms cover_cost_local_formula
end ComponentOrderCost
