import Lean

namespace ExactMinPlus

structure Entry (S W : Type) where
  signature : S
  cost : Nat
  witness : List W

variable {S W : Type}

/-- Replace a previous representative of the same signature by the cheaper one. -/
def insertBest [DecidableEq S] (e : Entry S W) : List (Entry S W) → List (Entry S W)
  | [] => [e]
  | a::as =>
      if a.signature=e.signature then
        if a.cost ≤ e.cost then a::as else e::as
      else a::insertBest e as

def prune [DecidableEq S] : List (Entry S W) → List (Entry S W)
  | [] => []
  | a::as => insertBest a (prune as)

def Dominates (xs ys : List (Entry S W)) : Prop :=
  ∀ y ∈ ys, ∃ x ∈ xs, x.signature=y.signature ∧ x.cost≤y.cost

theorem insert_subset [DecidableEq S] (e : Entry S W) (xs : List (Entry S W)) :
    ∀ x ∈ insertBest e xs, x ∈ e::xs := by
  induction xs with
  | nil => simp [insertBest]
  | cons a as ih =>
    intro x hx
    by_cases h : a.signature=e.signature
    · by_cases hc : a.cost≤e.cost
      · rw [insertBest,if_pos h,if_pos hc] at hx
        exact List.mem_cons_of_mem _ hx
      · rw [insertBest,if_pos h,if_neg hc] at hx
        rcases List.mem_cons.mp hx with he|hm
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · rw [insertBest,if_neg h] at hx
      rcases List.mem_cons.mp hx with he|hm
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl he))
      · rcases List.mem_cons.mp (ih x hm) with he|hm
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem insert_dominates [DecidableEq S] (e : Entry S W) (xs : List (Entry S W)) :
    Dominates (insertBest e xs) (e::xs) := by
  induction xs with
  | nil =>
    intro y hy
    exact ⟨y,by simpa [insertBest] using hy,rfl,Nat.le_refl _⟩
  | cons a as ih =>
    by_cases h : a.signature=e.signature
    · by_cases hc : a.cost≤e.cost
      · intro y hy
        simp only [insertBest,if_pos h,if_pos hc]
        rcases List.mem_cons.mp hy with hy|hy
        · subst y
          exact ⟨a,List.mem_cons_self,h,hc⟩
        · exact ⟨y,hy,rfl,Nat.le_refl _⟩
      · intro y hy
        simp only [insertBest,if_pos h,if_neg hc]
        rcases List.mem_cons.mp hy with hy|hy
        · subst y
          exact ⟨e,List.mem_cons_self,rfl,Nat.le_refl _⟩
        · rcases List.mem_cons.mp hy with hy|hy
          · subst y
            exact ⟨e,List.mem_cons_self,h.symm,by omega⟩
          · exact ⟨y,List.mem_cons_of_mem _ hy,rfl,Nat.le_refl _⟩
    · intro y hy
      simp only [insertBest,if_neg h]
      rcases List.mem_cons.mp hy with hy|hy
      · obtain ⟨x,hx,hs,hc⟩ := ih y (List.mem_cons.mpr (Or.inl hy))
        exact ⟨x,List.mem_cons_of_mem _ hx,hs,hc⟩
      · rcases List.mem_cons.mp hy with hy|hy
        · subst y
          exact ⟨a,List.mem_cons_self,rfl,Nat.le_refl _⟩
        · obtain ⟨x,hx,hs,hc⟩ := ih y (List.mem_cons_of_mem _ hy)
          exact ⟨x,List.mem_cons_of_mem _ hx,hs,hc⟩

theorem prune_subset [DecidableEq S] (xs : List (Entry S W)) :
    ∀ x ∈ prune xs, x∈xs := by
  induction xs with
  | nil => simp [prune]
  | cons a as ih =>
    intro x hx
    have he := insert_subset a (prune as) x hx
    rcases List.mem_cons.mp he with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (ih x h)

theorem prune_dominates [DecidableEq S] (xs : List (Entry S W)) :
    Dominates (prune xs) xs := by
  induction xs with
  | nil => intro y hy; contradiction
  | cons a as ih =>
    intro y hy
    rcases List.mem_cons.mp hy with h|h
    · subst y
      exact insert_dominates a (prune as) a List.mem_cons_self
    · obtain ⟨z,hz,hs,hc⟩ := ih y h
      obtain ⟨x,hx,hxs,hxc⟩ := insert_dominates a (prune as) z (List.mem_cons_of_mem _ hz)
      exact ⟨x,hx,hxs.trans hs,Nat.le_trans hxc hc⟩

def advance (combine : S → S → S) (a b : Entry S W) : Entry S W :=
  ⟨combine a.signature b.signature,a.cost+b.cost,a.witness++b.witness⟩

def expand (combine : S → S → S) (xs ys : List (Entry S W)) : List (Entry S W) :=
  xs.flatMap (fun x => ys.map (advance combine x))

theorem expand_member (combine : S → S → S) (xs ys : List (Entry S W)) (z : Entry S W) :
    z ∈ expand combine xs ys ↔ ∃ x∈xs, ∃ y∈ys, advance combine x y=z := by
  simp [expand,List.mem_flatMap,List.mem_map]

theorem expand_subset (combine : S → S → S)
    (xs xs' ys : List (Entry S W)) (h : ∀ x∈xs, x∈xs') :
    ∀ z∈expand combine xs ys, z∈expand combine xs' ys := by
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := (expand_member combine xs ys z).mp hz
  exact (expand_member combine xs' ys z).mpr ⟨x,h x hx,y,hy,he⟩

theorem expand_dominates (combine : S → S → S)
    (xs xs' ys : List (Entry S W)) (h : Dominates xs xs') :
    Dominates (expand combine xs ys) (expand combine xs' ys) := by
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := (expand_member combine xs' ys z).mp hz
  obtain ⟨a,ha,hs,hc⟩ := h x hx
  refine ⟨advance combine a y,(expand_member combine xs ys _).mpr ⟨a,ha,y,hy,rfl⟩,?_,?_⟩
  · subst z
    simp [advance,hs]
  · subst z
    simp only [advance]
    omega

theorem dominates_trans (xs ys zs : List (Entry S W))
    (h : Dominates xs ys) (h' : Dominates ys zs) : Dominates xs zs := by
  intro z hz
  obtain ⟨y,hy,hs,hc⟩ := h' z hz
  obtain ⟨x,hx,hxs,hxc⟩ := h y hy
  exact ⟨x,hx,hxs.trans hs,Nat.le_trans hxc hc⟩

/-- Genuine exhaustive cartesian expansion, keeping every witness. -/
def raw (combine : S → S → S) (start : List (Entry S W)) :
    List (List (Entry S W)) → List (Entry S W)
  | [] => start
  | row::rows => raw combine (expand combine start row) rows

/-- The dynamic program prunes after each row. -/
def dp [DecidableEq S] (combine : S → S → S) (start : List (Entry S W)) :
    List (List (Entry S W)) → List (Entry S W)
  | [] => start
  | row::rows => dp combine (prune (expand combine start row)) rows

/-- Every retained entry is a real witness, and every exhaustive entry
has a no-more-expensive retained representative of the same signature. -/
theorem dp_exact_general [DecidableEq S] (combine : S → S → S)
    (xs ys : List (Entry S W)) (rows : List (List (Entry S W)))
    (hsub : ∀ x ∈ xs, x ∈ ys) (hdom : Dominates xs ys) :
    (∀ x ∈ dp combine xs rows, x ∈ raw combine ys rows) ∧
      Dominates (dp combine xs rows) (raw combine ys rows) := by
  induction rows generalizing xs ys with
  | nil => exact ⟨hsub,hdom⟩
  | cons row rows ih =>
    simp only [dp,raw]
    apply ih
    · intro x hx
      exact expand_subset combine xs ys row hsub x (prune_subset _ x hx)
    · exact dominates_trans _ _ _ (prune_dominates _) (expand_dominates combine xs ys row hdom)

theorem dp_exact [DecidableEq S] (combine : S → S → S)
    (start : List (Entry S W)) (rows : List (List (Entry S W))) :
    (∀ x ∈ dp combine start rows, x ∈ raw combine start rows) ∧
      Dominates (dp combine start rows) (raw combine start rows) :=
  dp_exact_general combine start start rows (fun _ h => h) (fun y hy => ⟨y,hy,rfl,Nat.le_refl _⟩)

/-- An arbitrary final penalty depending only on the aggregate signature
preserves exact minima after pruning. -/
theorem final_cost_exact [DecidableEq S] (combine : S → S → S)
    (penalty : S → Nat) (start : List (Entry S W)) (rows : List (List (Entry S W))) :
    (∀ y ∈ raw combine start rows, ∃ x ∈ dp combine start rows,
      x.cost+penalty x.signature ≤ y.cost+penalty y.signature) ∧
    (∀ x ∈ dp combine start rows, x ∈ raw combine start rows) := by
  obtain ⟨hsub,hdom⟩ := dp_exact combine start rows
  refine ⟨?_,hsub⟩
  intro y hy
  obtain ⟨x,hx,hs,hc⟩ := hdom y hy
  exact ⟨x,hx,by rw [hs]; omega⟩

theorem insert_unique [DecidableEq S] (e : Entry S W) (xs : List (Entry S W))
    (h : (xs.map Entry.signature).Nodup) :
    ((insertBest e xs).map Entry.signature).Nodup := by
  induction xs with
  | nil => simp [insertBest]
  | cons a as ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    by_cases he : a.signature=e.signature
    · by_cases hc : a.cost ≤ e.cost
      · simpa [insertBest,he,hc] using h
      · simpa [insertBest,he,hc] using h
    · simp only [insertBest,if_neg he,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih h.2⟩
      intro hm
      obtain ⟨x,hx,hxs⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp (insert_subset e as x hx) with hx|hx
      · subst x
        exact he hxs.symm
      · exact h.1 (List.mem_map.mpr ⟨x,hx,hxs⟩)

theorem prune_unique [DecidableEq S] (xs : List (Entry S W)) :
    ((prune xs).map Entry.signature).Nodup := by
  induction xs with
  | nil => simp [prune]
  | cons a as ih => exact insert_unique a (prune as) ih

theorem dp_unique [DecidableEq S] (combine : S → S → S)
    (xs : List (Entry S W)) (rows : List (List (Entry S W)))
    (h : (xs.map Entry.signature).Nodup) :
    ((dp combine xs rows).map Entry.signature).Nodup := by
  induction rows generalizing xs with
  | nil => exact h
  | cons row rows ih =>
    exact ih _ (prune_unique _)

def chooseMinimum (penalty : S → Nat) : List (Entry S W) → Option (Entry S W)
  | [] => none
  | a::as =>
    match chooseMinimum penalty as with
    | none => some a
    | some b => if a.cost+penalty a.signature ≤ b.cost+penalty b.signature then some a else some b

theorem chooseMinimum_spec (penalty : S → Nat) (xs : List (Entry S W)) :
    (chooseMinimum penalty xs = none ↔ xs=[]) ∧
    (∀ x, chooseMinimum penalty xs=some x →
      x∈xs ∧ ∀ y∈xs, x.cost+penalty x.signature ≤ y.cost+penalty y.signature) := by
  induction xs with
  | nil => simp [chooseMinimum]
  | cons a as ih =>
    cases he : chooseMinimum penalty as with
    | none =>
      have hn := ih.1.mp he
      subst as
      simp [chooseMinimum]
    | some b =>
      obtain ⟨hb,hmin⟩ := ih.2 b he
      by_cases h : a.cost+penalty a.signature ≤ b.cost+penalty b.signature
      · simp only [chooseMinimum,he,if_pos h,Option.some_ne_none,List.cons_ne_nil,
          true_and,Option.some.injEq]
        intro x hx
        subst x
        refine ⟨List.mem_cons_self,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with hy|hy
        · subst y; omega
        · exact Nat.le_trans h (hmin y hy)
      · simp only [chooseMinimum,he,if_neg h,Option.some_ne_none,List.cons_ne_nil,
          true_and,Option.some.injEq]
        intro x hx
        subst x
        refine ⟨List.mem_cons_of_mem _ hb,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with hy|hy
        · subst y; omega
        · exact hmin y hy

/-- The computed witness is genuinely exhaustive-feasible and globally
optimal; failure exactly means no exhaustive witness exists. -/
theorem optimizer_exact [DecidableEq S] (combine : S → S → S) (penalty : S → Nat)
    (start : List (Entry S W)) (rows : List (List (Entry S W))) :
    (chooseMinimum penalty (dp combine start rows)=none ↔ raw combine start rows=[]) ∧
    (∀ x, chooseMinimum penalty (dp combine start rows)=some x →
      x∈raw combine start rows ∧
      ∀ y∈raw combine start rows, x.cost+penalty x.signature ≤ y.cost+penalty y.signature) := by
  obtain ⟨hsub,hdom⟩ := dp_exact combine start rows
  obtain ⟨he,hmin⟩ := chooseMinimum_spec penalty (dp combine start rows)
  constructor
  · rw [he]
    constructor
    · intro hd
      cases hr : raw combine start rows with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ raw combine start rows := by rw [hr]; exact List.mem_cons_self
        obtain ⟨x,hx,_,_⟩ := hdom y hy
        rw [hd] at hx
        contradiction
    · intro hr
      cases hd : dp combine start rows with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ dp combine start rows := by rw [hd]; exact List.mem_cons_self
        have hy := hsub x hx
        rw [hr] at hy
        contradiction
  · intro x hx
    obtain ⟨hxm,hopt⟩ := hmin x hx
    refine ⟨hsub x hxm,?_⟩
    intro y hy
    obtain ⟨z,hz,hs,hc⟩ := hdom y hy
    have hh := hopt z hz
    rw [hs] at hh
    omega

#print axioms insert_unique
#print axioms prune_unique
#print axioms dp_unique
#print axioms chooseMinimum_spec
#print axioms optimizer_exact
#print axioms insert_subset
#print axioms insert_dominates
#print axioms prune_subset
#print axioms prune_dominates
#print axioms expand_member
#print axioms expand_subset
#print axioms expand_dominates
#print axioms dp_exact_general
#print axioms dp_exact
#print axioms final_cost_exact
end ExactMinPlus
