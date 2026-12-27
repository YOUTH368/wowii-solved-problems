import TypedWord
namespace ParityAutomaton

abbrev Signature := Bool × Bool × Bool
abbrev CoverProfile := List (Nat × Signature)

def restrictedAdj (isCover : Nat → Bool) (H : Nat → Nat → Bool) (a b : Nat) : Bool :=
  H a b && !(isCover b)

def wordCoverProfile (isCover : Nat → Bool) (H : Nat → Nat → Bool)
    (past : List Nat) : List Nat → CoverProfile
  | [] => []
  | a::as =>
    let rest := wordCoverProfile isCover H (past ++ [a]) as
    if isCover a then
      (a,numericSignature (past.countP (restrictedAdj isCover H a))
        (as.countP (restrictedAdj isCover H a))) :: rest
    else rest

def flagCoverProfileStep (isCover : Nat → Bool) (K : Nat → List Nat)
    (q r : State) (a : Nat) (rest : CoverProfile) : CoverProfile :=
  if isCover a then (a,transitionSignature q r (K a)) :: rest else rest

inductive CoverTrace (C isCover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) : State → List Nat → Nat → CoverProfile → Prop where
  | nil (q : State) (h : ∀ t, (q t).live = false) :
      CoverTrace C isCover B L K q [] 0 []
  | cons (q r : State) (a : Nat) (as : List Nat) (c : Nat)
      (rest : CoverProfile) (h : step q r a)
      (ht : CoverTrace C isCover B L K r as c rest) :
      CoverTrace C isCover B L K q (a::as) (localCharge C B L q r a + c)
        (flagCoverProfileStep isCover K q r a rest)

theorem CoverTrace.costTrace {C isCover B L K q w c prof}
    (h : CoverTrace C isCover B L K q w c prof) :
    CostTrace C B L q w c := by
  induction h with
  | nil q h => exact .nil q h
  | cons q r a as c rest h ht ih => exact .cons q r a as c h ih

theorem signature_countP_exact (q r : State) (past future L : List Nat)
    (hPast : pastExact q past) (hFuture : trace r future) (hL : L.Nodup)
    (H : Nat → Bool) (hp : ∀ a ∈ past, a ∈ L ↔ H a = true)
    (hf : ∀ a ∈ future, a ∈ L ↔ H a = true) :
    transitionSignature q r L = numericSignature (past.countP H) (future.countP H) := by
  rw [← groupCount_neighbors H past L hL hp, ← groupCount_neighbors H future L hL hf]
  exact transitionSignature_exact q r past future L hPast hFuture

theorem CoverTrace.profile {C isCover B L K q w c prof}
    (h : CoverTrace C isCover B L K q w c prof)
    (H : Nat → Nat → Bool) (hK : exactLists (restrictedAdj isCover H) K)
    (past : List Nat) (hp : pastExact q past) :
    prof = wordCoverProfile isCover H past w := by
  induction h generalizing past with
  | nil q h => rfl
  | cons q r a as c rest h ht ih =>
    rw [wordCoverProfile,flagCoverProfileStep,ih _ (past_step_exact q r past a hp h)]
    by_cases he : isCover a = true
    · rw [if_pos he,if_pos he]
      have hT := signature_countP_exact q r past as (K a) hp ht.costTrace.trace
        (hK a).1 (restrictedAdj isCover H a) (fun t _ => (hK a).2 t)
        (fun t _ => (hK a).2 t)
      rw [hT]
    · rw [if_neg he,if_neg he]

theorem concrete_coverTrace (C isCover : Nat → Bool) (B : Bool)
    (H : Nat → Nat → Bool) (L K : Nat → List Nat)
    (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (past future : List Nat) :
    CoverTrace C isCover B L K (concrete past future) future
      (actualObjective C B H past future) (wordCoverProfile isCover H past future) := by
  induction future generalizing past with
  | nil =>
    apply CoverTrace.nil
    simp [concrete,count]
  | cons a as ih =>
    rw [actualObjective,← localCharge_exact C B H L hL
      (concrete past (a::as)) (concrete (past++[a]) as) a past as
      (concrete_past past (a::as)) (concrete_trace (past++[a]) as)]
    have hT := signature_countP_exact (concrete past (a::as)) (concrete (past++[a]) as)
      past as (K a) (concrete_past past (a::as)) (concrete_trace (past++[a]) as)
      (hK a).1 (restrictedAdj isCover H a) (fun t _ => (hK a).2 t) (fun t _ => (hK a).2 t)
    have he : wordCoverProfile isCover H past (a::as) =
      flagCoverProfileStep isCover K (concrete past (a::as)) (concrete (past++[a]) as) a
          (wordCoverProfile isCover H (past++[a]) as) := by
      simp [wordCoverProfile,flagCoverProfileStep,hT]
    rw [he]
    exact CoverTrace.cons _ _ _ _ _ _ (concrete_step past as a) (ih _)

theorem wordCoverProfile_order (isCover : Nat → Bool) (H : Nat → Nat → Bool)
    (past future : List Nat) :
    (wordCoverProfile isCover H past future).map Prod.fst = future.filter isCover := by
  induction future generalizing past with
  | nil => rfl
  | cons a as ih =>
    by_cases h : isCover a = true <;> simp [wordCoverProfile,h,ih]

theorem CoverTrace.profile_order {C isCover B L K q w c prof}
    (h : CoverTrace C isCover B L K q w c prof)
    (H : Nat → Nat → Bool) (hK : exactLists (restrictedAdj isCover H) K)
    (past : List Nat) (hp : pastExact q past) :
    prof.map Prod.fst = w.filter isCover := by
  rw [h.profile H hK past hp,wordCoverProfile_order]

theorem CoverTrace.acceptance_iff (C isCover : Nat → Bool) (B : Bool)
    (H : Nat → Nat → Bool) (L K : Nat → List Nat)
    (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (w : List Nat) (c : Nat) (prof : CoverProfile) :
    (∃ q : State, pastExact q [] ∧ CoverTrace C isCover B L K q w c prof) ↔
    c=actualObjective C B H [] w ∧ prof=wordCoverProfile isCover H [] w := by
  constructor
  · rintro ⟨q,hp,ht⟩
    exact ⟨ht.costTrace.objective H hL [] hp,ht.profile H hK [] hp⟩
  · rintro ⟨hc,hs⟩
    rw [hc,hs]
    exact ⟨concrete [] w,concrete_past [] w,concrete_coverTrace C isCover B H L K hL hK [] w⟩

#print axioms CoverTrace.costTrace
#print axioms signature_countP_exact
#print axioms CoverTrace.profile
#print axioms concrete_coverTrace
#print axioms wordCoverProfile_order
#print axioms CoverTrace.profile_order
#print axioms CoverTrace.acceptance_iff
end ParityAutomaton
