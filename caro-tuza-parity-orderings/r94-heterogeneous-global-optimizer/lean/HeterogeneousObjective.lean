/- SPDX-License-Identifier: MIT -/
import HeterogeneousCost
namespace ComponentOrderCost
open SixSignatureDP
theorem signatureMaskCost_cuts (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (p : Vertex → Bool) (pre xs : List Vertex) (hn : xs.Nodup) :
    signatureMaskCost B A C pen p pre xs =
      ((xs.filter p).map (fun v => signatureCost B A C pen v
        (pre ++ beforeAt v xs) (afterAt v xs))).sum := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have hn' := List.nodup_cons.mp hn
    have htail : ((xs.filter p).map (fun v =>
        signatureCost B A C pen v (pre ++ beforeAt v (x::xs)) (afterAt v (x::xs)))).sum =
        ((xs.filter p).map (fun v =>
        signatureCost B A C pen v ((pre ++ [x]) ++ beforeAt v xs) (afterAt v xs))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v hv
      have hne : x ≠ v := by
        intro h
        exact hn'.1 (h.symm ▸ (List.mem_filter.mp hv).1)
      simp [beforeAt,afterAt,hne,List.append_assoc]
    cases hp : p x
    · simp only [signatureMaskCost,hp,Bool.false_eq_true,if_false,Nat.zero_add,List.filter_cons]
      rw [ih _ hn'.2,htail]
    · simp only [signatureMaskCost,hp,if_true,List.filter_cons,List.map_cons,List.sum_cons]
      rw [ih _ hn'.2,htail]
      simp [beforeAt,afterAt]

theorem heterogeneous_cover_local (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat) (u : Nat)
    (ids : List Nat) (hn : ids.Nodup) (xs ys : List Vertex)
    (hx : ∀ j v, Vertex.outside j v ∈ xs → j ∈ ids)
    (hy : ∀ j v, Vertex.outside j v ∈ ys → j ∈ ids) :
    signatureCost B A C pen (.cover u) xs ys =
      pen (.cover u) (summary
        (maskCount (adj B A C (.cover u)) isCover (xs.filter isCover) +
        (ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
          (xs.filter (localView j)))).sum)
        (maskCount (adj B A C (.cover u)) isCover (ys.filter isCover) +
        (ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
          (ys.filter (localView j)) )).sum)) := by
  unfold signatureCost
  simp only [cover_contribution_local, component_contribution_local]
  rw [exact_cover_neighbours B A C u ids hn xs hx,
      exact_cover_neighbours B A C u ids hn ys hy]

def heterogeneousCoverFromProjections
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (u : Nat) : Nat :=
  pen (.cover u) (foldFlags
    ((coverBaseCounts B A C u cv :: ids.map (fun j => componentCounts B A C u j (loc j))).map
      (fun x => summary x.1 x.2)))

theorem actual_heterogeneous_cover_from_flags
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (hn : ids.Nodup) (zs cv : List Vertex)
    (loc : Nat → List Vertex) (u : Nat)
    (hm : ∀ j w, Vertex.outside j w ∈ zs → j ∈ ids)
    (hcv : zs.filter isCover = cv)
    (hloc : ∀ j ∈ ids, zs.filter (localView j) = loc j) :
    signatureCost B A C pen (.cover u) (beforeAt (.cover u) zs) (afterAt (.cover u) zs) =
      heterogeneousCoverFromProjections B A C pen ids cv loc u := by
  rw [heterogeneous_cover_local B A C pen u ids hn _ _
    (fun j a h => hm j a (beforeAt_subset _ _ h))
    (fun j a h => hm j a (afterAt_subset _ _ h))]
  rw [← beforeAt_filter isCover _ _ rfl,← afterAt_filter isCover _ _ rfl,hcv]
  have hB : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
      ((beforeAt (.cover u) zs).filter (localView j))) =
      (ids.map (fun j => componentCounts B A C u j (loc j))).map Prod.fst := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [← beforeAt_filter (localView j) _ _ rfl,hloc j hj]
    rfl
  have hA : ids.map (fun j => maskCount (adj B A C (.cover u)) (inComponent j)
      ((afterAt (.cover u) zs).filter (localView j))) =
      (ids.map (fun j => componentCounts B A C u j (loc j))).map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [← afterAt_filter (localView j) _ _ rfl,hloc j hj]
    rfl
  rw [hB,hA]
  unfold heterogeneousCoverFromProjections
  rw [folded_summary,folded_counts]
  rfl

def heterogeneousObjective (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex) : Nat :=
  (cv.map (fun v => match v with
    | .cover u => heterogeneousCoverFromProjections B A C pen ids cv loc u
    | .outside _ _ => 0)).sum +
  (ids.map (fun j => selectedSignatureCost B A C pen j [] (loc j))).sum

/-- Exact objective of every physical global permutation is the local
row sum and folded per-cover flags, evaluated on its literal projections. -/
theorem actual_heterogeneous_from_flags
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (hn : ids.Nodup) (zs cv : List Vertex)
    (loc : Nat → List Vertex)
    (hz : zs.Nodup)
    (hm : ∀ j w, Vertex.outside j w ∈ zs → j ∈ ids)
    (hcv : zs.filter isCover = cv)
    (hloc : ∀ j ∈ ids, zs.filter (localView j) = loc j) :
    signatureMaskCost B A C pen (fun _ => true) [] zs =
      heterogeneousObjective B A C pen ids cv loc := by
  rw [heterogeneous_decomposition B A C pen ids hn zs hm,
    heterogeneousObjective,signatureMaskCost_cuts B A C pen isCover [] zs hz]
  simp only [List.nil_append]
  have hcv' : ∀ v ∈ cv, isCover v = true := by
    intro v hv
    exact (List.mem_filter.mp (hcv.symm ▸ hv)).2
  rw [hcv]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    cases v with
    | outside =>
      have h := hcv' _ hv
      contradiction
    | cover u =>
      exact actual_heterogeneous_cover_from_flags B A C pen ids hn zs cv loc u hm hcv hloc
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [hloc j hj]

/-- Completeness direction: any combination of compatible actual local
orders yields a global physical order attaining the computed objective. -/
theorem heterogeneous_objective_realized
    (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool) (pen : Vertex → Flag → Nat)
    (ids : List Nat) (hn : ids.Nodup)
    (cv : List Vertex) (loc : Nat → List Vertex)
    (hc : cv.Nodup) (hcc : ∀ v ∈ cv, isCover v = true)
    (hl : ∀ j ∈ ids, (loc j).Nodup ∧ (loc j).filter isCover = cv ∧
       ∀ v ∈ loc j, localView j v = true) :
    ∃ zs : List Vertex, zs.Nodup ∧ zs.filter isCover = cv ∧
      (∀ j ∈ ids, zs.filter (localView j) = loc j) ∧
      (∀ v, v ∈ zs ↔ v ∈ cv ∨ ∃ j ∈ ids, v ∈ loc j) ∧
      signatureMaskCost B A C pen (fun _ => true) [] zs =
        heterogeneousObjective B A C pen ids cv loc := by
  obtain ⟨zs,hz,hzc,hzr,hzm⟩ := component_order_amalgamation ids hn cv loc hc hcc hl
  refine ⟨zs,hz,hzc,hzr,hzm,?_⟩
  apply actual_heterogeneous_from_flags B A C pen ids hn zs cv loc hz ?_ hzc hzr
  intro j u h
  rcases (hzm (.outside j u)).mp h with h | ⟨i,hi,h⟩
  · have hc' := hcc _ h
    contradiction
  · have hv := (hl i hi).2.2 _ h
    have he : j = i := beq_iff_eq.mp hv
    exact he.symm ▸ hi


def heterogeneousVectorPenalty (pen : Vertex → Flag → Nat) (cv : List Vertex) (sig : List Flag) : Nat :=
  (List.zipWith pen cv sig).sum

theorem zipWith_map_self {α β γ : Type} (f : α → β → γ) (g : α → β) (xs : List α) :
    List.zipWith f xs (xs.map g) = xs.map (fun x => f x (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem heterogeneousObjective_vector (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (pen : Vertex → Flag → Nat) (ids : List Nat) (cv : List Vertex) (loc : Nat → List Vertex)
    (hcv : ∀ v ∈ cv, isCover v = true) :
    heterogeneousObjective B A C pen ids cv loc =
      heterogeneousVectorPenalty pen cv
        ((ids.map (fun j => componentVector B A C cv j (loc j))).foldl
          combineVector (coverVector B A C cv)) +
        (ids.map (fun j => selectedSignatureCost B A C pen j [] (loc j))).sum := by
  unfold heterogeneousObjective heterogeneousVectorPenalty coverVector componentVector
  rw [foldVector_map,zipWith_map_self]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  cases v with
  | outside =>
    have h := hcv _ hv
    contradiction
  | cover u =>
    unfold heterogeneousCoverFromProjections
    dsimp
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
    simpa only [Function.comp_def] using congrArg (pen (.cover u)) (h ids (summary (coverBaseCounts B A C u cv).1 (coverBaseCounts B A C u cv).2))


#print axioms signatureMaskCost_cuts
#print axioms heterogeneous_cover_local
#print axioms actual_heterogeneous_cover_from_flags
#print axioms actual_heterogeneous_from_flags
#print axioms heterogeneous_objective_realized
#print axioms heterogeneousObjective_vector
end ComponentOrderCost
