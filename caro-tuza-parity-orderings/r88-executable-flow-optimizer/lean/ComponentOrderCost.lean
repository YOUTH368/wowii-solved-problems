import Lean

namespace ComponentOrderCost

inductive Vertex where
  | cover (label : Nat)
  | outside (component label : Nat)
deriving DecidableEq, BEq

def inComponent (j : Nat) : Vertex → Bool
  | .cover _ => false
  | .outside c _ => c == j

def localView (j : Nat) : Vertex → Bool
  | .cover _ => true
  | .outside c _ => c == j

def adj (B : Nat → Nat → Bool) (A : Nat → Nat → Nat → Bool)
    (C : Nat → Nat → Nat → Bool) : Vertex → Vertex → Bool
  | .cover u, .cover v => B u v
  | .cover u, .outside j v => A j v u
  | .outside j v, .cover u => A j v u
  | .outside i u, .outside j v => (i == j) && C i u v

theorem count_preserved {α : Type} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (xs : List α) :
    (xs.filter q).countP p = xs.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x
    · simp [hp,hq,ih]
    · simp [hp,hq,ih]
    · have hh := h x hp
      rw [hq] at hh
      contradiction
    · simp [hp,hq,ih]

theorem outside_neighbour_visible (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (j u : Nat) (v : Vertex)
    (h : adj B A C (.outside j u) v = true) :
    localView j v = true := by
  cases v with
  | cover => rfl
  | outside i v =>
    simp only [adj, Bool.and_eq_true] at h
    have he : j = i := beq_iff_eq.mp h.1
    subst i
    simp [localView]

theorem outside_count_preserved (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (j u : Nat) (xs : List Vertex) :
    (xs.filter (localView j)).countP (adj B A C (.outside j u)) =
      xs.countP (adj B A C (.outside j u)) := by
  apply count_preserved
  exact outside_neighbour_visible B A C j u

-- Both objectives are handled by the same local cost.
def defect (typeB : Bool) (earlier later : Nat) : Nat :=
  if earlier != 0 && earlier % 2 == 0 && (!typeB || later != 0)
  then 1 else 0

def cost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (v : Vertex) (before after : List Vertex) : Nat :=
  defect typeB (before.countP (adj B A C v)) (after.countP (adj B A C v))

theorem outside_cost_preserved (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool) (j u : Nat)
    (before after : List Vertex) :
    cost B A C typeB (.outside j u) (before.filter (localView j))
      (after.filter (localView j)) =
    cost B A C typeB (.outside j u) before after := by
  unfold cost
  rw [outside_count_preserved, outside_count_preserved]

-- The partial objective sums penalties only at vertices of component j.
def selectedCost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (j : Nat) (before : List Vertex) : List Vertex → Nat
  | [] => 0
  | v :: after =>
    (if inComponent j v then cost B A C typeB v before after else 0)
      + selectedCost B A C typeB j (before ++ [v]) after

theorem selectedCost_filter (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool) (j : Nat)
    (before after : List Vertex) :
    selectedCost B A C typeB j (before.filter (localView j))
      (after.filter (localView j)) =
    selectedCost B A C typeB j before after := by
  induction after generalizing before with
  | nil => rfl
  | cons v xs ih =>
    cases v with
    | cover u =>
      simp only [List.filter_cons, localView, if_true, selectedCost,
        inComponent, Bool.false_eq_true, if_false, Nat.zero_add]
      simpa [List.filter_append, List.filter_cons, localView] using ih (before ++ [Vertex.cover u])
    | outside i u =>
      by_cases h : i = j
      · subst i
        simp only [List.filter_cons, localView, beq_self_eq_true, if_true,
          selectedCost, inComponent]
        rw [outside_cost_preserved]
        congr 1
        simpa [List.filter_append, localView] using ih (before ++ [Vertex.outside j u])
      · have hn : (i == j) = false := by simp [h]
        simp only [List.filter_cons, localView, hn, Bool.false_eq_true,
          if_false, selectedCost, inComponent, Nat.zero_add]
        have hh := ih (before ++ [Vertex.outside i u])
        simpa [List.filter_append, localView, hn] using hh

theorem same_component_view_same_cost (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool) (j : Nat)
    (xs ys : List Vertex)
    (h : xs.filter (localView j) = ys.filter (localView j)) :
    selectedCost B A C typeB j [] xs =
      selectedCost B A C typeB j [] ys := by
  rw [← selectedCost_filter B A C typeB j [] xs,
      ← selectedCost_filter B A C typeB j [] ys, h]

def isCover : Vertex → Bool
  | .cover _ => true
  | .outside _ _ => false

def maskCost (B : Nat → Nat → Bool) (A C : Nat → Nat → Nat → Bool)
    (typeB : Bool) (p : Vertex → Bool) (before : List Vertex) : List Vertex → Nat
  | [] => 0
  | v :: after =>
    (if p v then cost B A C typeB v before after else 0)
      + maskCost B A C typeB p (before ++ [v]) after

theorem selected_eq_mask (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool) (j : Nat)
    (before after : List Vertex) :
    selectedCost B A C typeB j before after =
      maskCost B A C typeB (inComponent j) before after := by
  induction after generalizing before with
  | nil => rfl
  | cons v xs ih => simp only [selectedCost, maskCost, ih]

-- A family of masks with one active mask at every occurrence partitions the penalty.
theorem sum_mask_point (masks : List (Vertex → Bool)) (v : Vertex) (c : Nat) :
    (masks.map (fun p => if p v then c else 0)).sum =
      masks.countP (fun p => p v) * c := by
  induction masks with
  | nil => simp
  | cons p ps ih =>
    cases h : p v <;> simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum =
    (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc,Nat.add_left_comm]

theorem exact_partition_cost (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (masks : List (Vertex → Bool)) (before after : List Vertex)
    (h : ∀ v ∈ after, masks.countP (fun p => p v) = 1) :
    (masks.map (fun p => maskCost B A C typeB p before after)).sum =
      maskCost B A C typeB (fun _ => true) before after := by
  induction after generalizing before with
  | nil =>
    induction masks with
    | nil => rfl
    | cons p ps ih => simp_all [maskCost]
  | cons v xs ih =>
    simp only [maskCost, if_true]
    rw [sum_map_add, sum_mask_point, h v List.mem_cons_self, Nat.one_mul]
    rw [ih (before ++ [v]) (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem component_masks_count (ids : List Nat) (j : Nat)
    (hn : ids.Nodup) (h : j ∈ ids) :
    ((isCover :: ids.map inComponent).countP
        (fun p => p (.outside j 0))) = 1 := by
  simp only [List.countP_cons, isCover, Bool.false_eq_true, if_false,
    List.countP_map, Function.comp_def, inComponent]
  have hc : ids.countP (fun x => j == x) = ids.count j := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro x _
    simp only [beq_iff_eq]
    exact eq_comm
  rw [hc, hn.count, if_pos h]

theorem cover_masks_count (ids : List Nat) (u : Nat) :
    ((isCover :: ids.map inComponent).countP (fun p => p (.cover u))) = 1 := by
  simp only [List.countP_cons, isCover, if_true, List.countP_map,
    Function.comp_def, inComponent]
  simp

theorem exact_component_decomposition (B : Nat → Nat → Bool)
    (A C : Nat → Nat → Nat → Bool) (typeB : Bool)
    (ids : List Nat) (hn : ids.Nodup) (xs : List Vertex)
    (hm : ∀ j u, Vertex.outside j u ∈ xs → j ∈ ids) :
    maskCost B A C typeB (fun _ => true) [] xs =
      maskCost B A C typeB isCover [] xs +
        (ids.map (fun j => selectedCost B A C typeB j []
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
  rw [← exact_partition_cost B A C typeB _ [] xs hp]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have hh := selectedCost_filter B A C typeB j [] xs
  simp only [List.filter_nil] at hh
  rw [hh, selected_eq_mask]

#print axioms sum_mask_point
#print axioms exact_partition_cost
#print axioms component_masks_count
#print axioms cover_masks_count
#print axioms exact_component_decomposition
#print axioms outside_neighbour_visible
#print axioms outside_count_preserved
#print axioms outside_cost_preserved
#print axioms selectedCost_filter
#print axioms same_component_view_same_cost
end ComponentOrderCost
