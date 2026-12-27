import RefineLabels
namespace ParityAutomaton

def localVertices (k m : Nat) : List (LocalVertex k m) :=
  (List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr

def localCover {k m : Nat} : LocalVertex k m → Bool
  | .inl _ => true
  | .inr _ => false

theorem localVertices_nodup (k m : Nat) : (localVertices k m).Nodup := by
  unfold localVertices
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Pairwise.map Sum.inl (fun _ _ h he => h (Sum.inl.inj he))
      (List.nodup_finRange k)
  · exact List.Pairwise.map Sum.inr (fun _ _ h he => h (Sum.inr.inj he))
      (List.nodup_finRange m)
  · intro a ha b hb he
    obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
    rw [← hu,← hv] at he
    contradiction

theorem localVertices_all {k m : Nat} (v : LocalVertex k m) :
    v ∈ localVertices k m := by
  unfold localVertices
  cases v with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
  | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩)

theorem refined_cover_filter {k m t : Nat} (base : Fin m → Fin t)
    (X : Fin m → Fin k → Bool) (w : List (LocalVertex k m)) :
    w.filter (coverLabel k ∘ refinedLabel base X) = w.filter localCover := by
  have he : coverLabel k ∘ refinedLabel base X = localCover := by
    funext v
    exact coverLabel_refined base X v
  rw [he]

theorem mapped_cover_labels {k m t : Nat} (base : Fin m → Fin t)
    (X : Fin m → Fin k → Bool) (desired : List (Fin k)) :
    (desired.map (Sum.inl : Fin k → LocalVertex k m)).map (refinedLabel base X) =
      desired.map Fin.val := by
  induction desired with
  | nil => rfl
  | cons u us ih => simp [refinedLabel,refinedInfo,encodeInfo,ih]

theorem FiniteCoverTrace.wordBound {n C isCover B L K q w c prof}
    (h : FiniteCoverTrace n C isCover B L K q w c prof) :
    ∀ a ∈ w, a<n := by
  induction h with
  | nil q hn => simp
  | cons q r a as c rest hs ht ih =>
    intro b hb
    rcases List.mem_cons.mp hb with e|h
    · rw [e]
      exact a.isLt
    · exact ih b h

def rowLabel {k m t : Nat} (base : Fin m → Fin t) (X : Fin m → Fin k → Bool) :
    Nat → Nat := fun a => count a ((localVertices k m).map (refinedLabel base X))

def rowAcceptance {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (D : Fin t → Fin t → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) : Prop :=
  let n := labelBound k t
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  prof.map Prod.fst=desired.map Fin.val ∧
    ∃ w : List Nat, (∀ a, rowLabel base X a=count a w) ∧
      FiniteCoverTrace n (fun a => !(cover a)) cover typeB L K
        (startFinite n (rowLabel base X)) w charge prof

def physicalRow {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) : Prop :=
  let A := localAdj B X E
  let lab := refinedLabel base X
  ∃ order : List (LocalVertex k m), (localVertices k m).Perm order ∧
    order.filter localCover=desired.map Sum.inl ∧
    physicalObjective (fun a => !(coverLabel k a)) typeB A lab [] order=charge ∧
    physicalCoverProfile lab A (coverLabel k) [] order=prof

/-- Exact equality of the finite automaton row's possible objective/profile values
    and the possible values from distinct physical local orders. -/
theorem refined_local_row_iff {k m t : Nat} (base : Fin m → Fin t)
    (B : Fin k → Fin k → Bool) (X : Fin m → Fin k → Bool) (E : Fin m → Fin m → Bool)
    (D : Fin t → Fin t → Bool) (hbase : ∀ x y, x≠y → E x y = D (base x) (base y))
    (typeB : Bool) (desired : List (Fin k)) (charge : Nat) (prof : CoverProfile) :
    rowAcceptance base B X D typeB desired charge prof ↔
      physicalRow base B X E typeB desired charge prof := by
  let n := labelBound k t
  let lab := refinedLabel base X
  let A := localAdj B X E
  let H := refinedAdj k t B D
  let cover := coverLabel k
  let C := fun a => !(cover a)
  let L := neighborLists n H
  let K := neighborLists n (restrictedAdj cover H)
  have hH : homogeneous lab A H := refined_homogeneous base B X E D hbase
  have hL : exactLists H L := refined_exactLists k t B D
  have hK : exactLists (restrictedAdj cover H) K := refined_restrictedLists k t B D
  have hN := localVertices_nodup k m
  unfold rowAcceptance physicalRow
  constructor
  · rintro ⟨hp,w,hm,ht⟩
    have hword := ht.wordBound
    have h := (finite_typed_cover_acceptance lab A H hH C cover typeB L K hL hK
      (localVertices k m) n w hN charge prof hword).mp ⟨hm,ht⟩
    obtain ⟨order,hperm,hmap,hcharge,hprof⟩ := h
    refine ⟨order,hperm,?_,hcharge,hprof⟩
    rw [← refined_cover_filter base X order]
    apply physical_cover_order_exact lab A cover (localVertices k m) order (desired.map Sum.inl)
      hperm (fun u _ v _ hu hv he => cover_refined_inj base X u v hu hv he)
    · intro v hv
      obtain ⟨u,_,he⟩ := List.mem_map.mp hv
      subst v
      refine ⟨localVertices_all _,?_⟩
      exact coverLabel_refined base X _
    · rw [hprof,hp]
      exact (mapped_cover_labels base X desired).symm
  · rintro ⟨order,hperm,hcover,hcharge,hprof⟩
    refine ⟨?_,order.map lab,?_⟩
    · rw [← hprof,physical_profile_order lab A cover [] order]
      change ((order.filter (coverLabel k ∘ refinedLabel base X)).map lab) = _
      rw [refined_cover_filter base X order,hcover,mapped_cover_labels base X desired]
    · have hword : ∀ a ∈ order.map lab, a<n := by
        intro a ha
        obtain ⟨v,_,he⟩ := List.mem_map.mp ha
        rw [← he]
        exact refined_label_bound base X v
      exact (finite_typed_cover_acceptance lab A H hH C cover typeB L K hL hK
        (localVertices k m) n (order.map lab) hN charge prof hword).mpr
        ⟨order,hperm,rfl,hcharge,hprof⟩

#print axioms localVertices_nodup
#print axioms localVertices_all
#print axioms refined_cover_filter
#print axioms mapped_cover_labels
#print axioms FiniteCoverTrace.wordBound
#print axioms refined_local_row_iff
end ParityAutomaton
