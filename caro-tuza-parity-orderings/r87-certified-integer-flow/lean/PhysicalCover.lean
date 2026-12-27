import CoverTrace
namespace ParityAutomaton

def physicalOutsideAdj {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (isCover : Nat → Bool) (v u : α) : Bool := A v u && !(isCover (lab u))

theorem physical_outside_homogeneous {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (isCover : Nat → Bool) (hh : homogeneous lab A H) :
    homogeneous lab (physicalOutsideAdj lab A isCover) (restrictedAdj isCover H) := by
  intro v u hne
  simp [physicalOutsideAdj,restrictedAdj,hh v u hne]

def physicalCoverProfile {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (isCover : Nat → Bool) (past : List α) : List α → CoverProfile
  | [] => []
  | v::vs =>
    let rest := physicalCoverProfile lab A isCover (past++[v]) vs
    if isCover (lab v) then
      (lab v,numericSignature (past.countP (physicalOutsideAdj lab A isCover v))
        (vs.countP (physicalOutsideAdj lab A isCover v))) :: rest
    else rest

theorem physical_profile_exact {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (isCover : Nat → Bool) (hh : homogeneous lab A H)
    (past future : List α) (hp : (past++future).Nodup) :
    physicalCoverProfile lab A isCover past future =
      wordCoverProfile isCover H (past.map lab) (future.map lab) := by
  induction future generalizing past with
  | nil => rfl
  | cons v vs ih =>
    have hp' := List.nodup_append.mp hp
    have hvpast : v ∉ past := fun h => (hp'.2.2 v h v List.mem_cons_self) rfl
    have hvfuture : v ∉ vs := (List.nodup_cons.mp hp'.2.1).1
    have hn : ((past ++ [v]) ++ vs).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp
    have hh' := physical_outside_homogeneous lab A H isCover hh
    rw [physicalCoverProfile,ih _ hn,List.map_append,List.map_cons,List.map_nil,
      physical_neighbors lab _ _ hh' v past hvpast, physical_neighbors lab _ _ hh' v vs hvfuture,
      List.map_cons,wordCoverProfile]

theorem physical_profile_order {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (isCover : Nat → Bool) (past future : List α) :
    (physicalCoverProfile lab A isCover past future).map Prod.fst =
      (future.filter (isCover ∘ lab)).map lab := by
  induction future generalizing past with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : isCover (lab v) = true
    · simp [physicalCoverProfile,Function.comp_def,h,ih]
    · simp [physicalCoverProfile,Function.comp_def,h,ih]

theorem cover_list_injective {α : Type} (lab : α → Nat) (isCover : Nat → Bool)
    (vertices xs ys : List α)
    (hinj : ∀ v ∈ vertices, ∀ u ∈ vertices, isCover (lab v) = true →
      isCover (lab u) = true → lab v = lab u → v = u)
    (hx : ∀ v ∈ xs, v ∈ vertices ∧ isCover (lab v) = true)
    (hy : ∀ v ∈ ys, v ∈ vertices ∧ isCover (lab v) = true)
    (he : xs.map lab = ys.map lab) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    have hnil : ys.map lab = [] := he.symm
    exact (List.map_eq_nil_iff.mp hnil).symm
  | cons v vs ih =>
    cases ys with
    | nil => simp at he
    | cons u us =>
      have hm : lab v = lab u ∧ vs.map lab = us.map lab := by simpa using he
      have hv := hx v List.mem_cons_self
      have hu := hy u List.mem_cons_self
      have hV := hinj v hv.1 u hu.1 hv.2 hu.2 hm.1
      have ht := ih us (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) hm.2
      rw [hV,ht]

theorem physical_cover_order_exact {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (isCover : Nat → Bool) (vertices order desired : List α)
    (hperm : vertices.Perm order)
    (hinj : ∀ v ∈ vertices, ∀ u ∈ vertices, isCover (lab v) = true →
      isCover (lab u) = true → lab v = lab u → v = u)
    (hd : ∀ v ∈ desired, v ∈ vertices ∧ isCover (lab v) = true)
    (hprof : (physicalCoverProfile lab A isCover [] order).map Prod.fst = desired.map lab) :
    order.filter (isCover ∘ lab) = desired := by
  have hmem : ∀ v ∈ order.filter (isCover ∘ lab),
      v ∈ vertices ∧ isCover (lab v) = true := by
    intro v hv
    have hm := List.mem_filter.mp hv
    exact ⟨hperm.mem_iff.mpr hm.1,hm.2⟩
  have hmap : (order.filter (isCover ∘ lab)).map lab = desired.map lab := by
    rw [← physical_profile_order lab A isCover [] order,hprof]
  exact cover_list_injective lab isCover vertices _ desired hinj hmem hd hmap

theorem typed_cover_acceptance_iff {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C isCover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (vertices : List α) (w : List Nat) (hn : vertices.Nodup) (c : Nat) (prof : CoverProfile) :
    ((∀ t, count t (vertices.map lab) = count t w) ∧
      ∃ q : State, pastExact q [] ∧ CoverTrace C isCover B L K q w c prof) ↔
    ∃ order : List α, vertices.Perm order ∧ order.map lab = w ∧
      physicalObjective C B A lab [] order = c ∧
      physicalCoverProfile lab A isCover [] order = prof := by
  constructor
  · rintro ⟨hm,q,hp,ht⟩
    obtain ⟨order,hperm,he,hcost⟩ := lift_automaton_cost lab A H hh C B L hL
      vertices w q c hn hm hp ht.costTrace
    have hor : order.Nodup := hperm.nodup_iff.mp hn
    refine ⟨order,hperm,he,hcost,?_⟩
    rw [physical_profile_exact lab A H isCover hh [] order (by simpa using hor),he]
    exact (ht.profile H hK [] hp).symm
  · rintro ⟨order,hperm,he,hcost,hprof⟩
    have hor : order.Nodup := hperm.nodup_iff.mp hn
    refine ⟨(exact_multiplicities_iff lab vertices w).mpr ⟨order,hperm,he⟩,?_⟩
    apply (CoverTrace.acceptance_iff C isCover B H L K hL hK w c prof).mpr
    constructor
    · rw [← hcost,physical_objective_exact lab A H hh C B [] order (by simpa using hor),he]
      rfl
    · rw [← hprof,physical_profile_exact lab A H isCover hh [] order (by simpa using hor),he]
      rfl

theorem typed_cover_witness {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C isCover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (vertices desired : List α) (w : List Nat) (hn : vertices.Nodup) (c : Nat) (prof : CoverProfile)
    (hm : ∀ t, count t (vertices.map lab) = count t w)
    (q : State) (hp : pastExact q []) (ht : CoverTrace C isCover B L K q w c prof)
    (hinj : ∀ v ∈ vertices, ∀ u ∈ vertices, isCover (lab v) = true →
      isCover (lab u) = true → lab v = lab u → v = u)
    (hd : ∀ v ∈ desired, v ∈ vertices ∧ isCover (lab v) = true)
    (hs : prof.map Prod.fst = desired.map lab) :
    ∃ order : List α, vertices.Perm order ∧ order.map lab = w ∧
      physicalObjective C B A lab [] order = c ∧
      physicalCoverProfile lab A isCover [] order = prof ∧
      order.filter (isCover ∘ lab) = desired := by
  obtain ⟨order,hperm,he,hcost,hprof⟩ :=
    (typed_cover_acceptance_iff lab A H hh C isCover B L K hL hK vertices w hn c prof).mp
      ⟨hm,q,hp,ht⟩
  refine ⟨order,hperm,he,hcost,hprof,?_⟩
  apply physical_cover_order_exact lab A isCover vertices order desired hperm hinj hd
  rwa [hprof]

#print axioms physical_outside_homogeneous
#print axioms physical_profile_exact
#print axioms physical_profile_order
#print axioms cover_list_injective
#print axioms physical_cover_order_exact
#print axioms typed_cover_acceptance_iff
#print axioms typed_cover_witness
end ParityAutomaton
