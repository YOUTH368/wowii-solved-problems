import FiniteFlags
namespace ParityAutomaton

inductive FiniteCoverTrace (n : Nat) (C isCover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) : finiteState n → List Nat → Nat → CoverProfile → Prop where
  | nil (q : finiteState n) (hn : ∀ t : Fin n, (decodeFlags (q t)).live=false) :
      FiniteCoverTrace n C isCover B L K q [] 0 []
  | cons (q r : finiteState n) (a : Fin n) (as : List Nat) (c : Nat) (rest : CoverProfile)
      (hs : finiteStep q r a)
      (ht : FiniteCoverTrace n C isCover B L K r as c rest) :
      FiniteCoverTrace n C isCover B L K q (a.val::as)
        (localCharge C B L (embedState q) (embedState r) a.val + c)
        (flagCoverProfileStep isCover K (embedState q) (embedState r) a.val rest)

theorem FiniteCoverTrace.coverTrace {n C isCover B L K q w c prof}
    (h : FiniteCoverTrace n C isCover B L K q w c prof) :
    CoverTrace C isCover B L K (embedState q) w c prof := by
  induction h with
  | nil q hn =>
    apply CoverTrace.nil
    intro t
    by_cases ht : t<n
    · simpa [embedState,ht] using hn ⟨t,ht⟩
    · simp [embedState,ht,deadFlags]
  | cons q r a as c rest hs ht ih =>
    exact CoverTrace.cons _ _ _ _ _ _ ((finiteStep_iff q r a).mp hs) ih

theorem CoverTrace.finiteCoverTrace {C isCover B L K q w c prof}
    (h : CoverTrace C isCover B L K q w c prof)
    (n : Nat) (hword : ∀ a ∈ w, a<n) (hsupport : supportedState n q) :
    FiniteCoverTrace n C isCover B L K (restrictState q) w c prof := by
  induction h with
  | nil q hn =>
    apply FiniteCoverTrace.nil
    intro t
    have he := embed_restrict q hsupport
    have hx := congrFun he t.val
    simp [embedState,t.isLt] at hx
    rw [hx]
    exact hn t.val
  | cons q r a as c rest hstep htrace ih =>
    have ha := hword a List.mem_cons_self
    have hRs := step_supported q r a ha hsupport hstep
    have eQ := embed_restrict q hsupport
    have eR := embed_restrict r hRs
    have hS : finiteStep (restrictState (n:=n) q) (restrictState r) ⟨a,ha⟩ := by
      apply (finiteStep_iff _ _ _).mpr
      rw [eQ,eR]
      exact hstep
    have hT := ih (fun a ha => hword a (List.mem_cons_of_mem _ ha)) hRs
    have hF := FiniteCoverTrace.cons _ _ ⟨a,ha⟩ _ _ _ hS hT
    rwa [eQ,eR] at hF

def startFinite (n : Nat) (m : Nat → Nat) : finiteState n :=
  fun t => encodeFlags ⟨false,false,m t.val != 0⟩

theorem start_fresh (n : Nat) (m : Nat → Nat) :
    pastExact (embedState (startFinite n m)) [] := by
  apply fresh_exact
  intro t
  by_cases h : t<n
  · have hv : validFlags ⟨false,false,m t != 0⟩ := by simp [validFlags]
    simp [embedState,h,startFinite,decode_encode _ hv]
  · simp [embedState,h,deadFlags]

theorem concrete_supported (n : Nat) (past future : List Nat)
    (hp : ∀ t ∈ past, t<n) (hf : ∀ t ∈ future, t<n) :
    supportedState n (concrete past future) := by
  constructor
  · intro t ht
    exact past_flags_valid _ _ (concrete_past past future) t
  · intro t ht
    have hPast : count t past=0 := by
      apply List.countP_eq_zero.mpr
      intro a ha hA
      have he : a=t := beq_iff_eq.mp hA
      have H := hp a ha
      omega
    have hFuture : count t future=0 := by
      apply List.countP_eq_zero.mpr
      intro a ha hA
      have he : a=t := beq_iff_eq.mp hA
      have H := hf a ha
      omega
    simp [concrete,deadFlags,hPast,hFuture]

theorem concrete_start (n : Nat) (m : Nat → Nat) (w : List Nat)
    (hm : ∀ t<n, m t=count t w) :
    restrictState (n:=n) (concrete [] w) = startFinite n m := by
  funext t
  simp [restrictState,concrete,startFinite,count,hm t.val t.isLt]

theorem finite_cover_acceptance_iff (n : Nat) (C isCover : Nat → Bool) (B : Bool)
    (H : Nat → Nat → Bool) (L K : Nat → List Nat)
    (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (m : Nat → Nat) (w : List Nat) (c : Nat) (prof : CoverProfile)
    (hword : ∀ a ∈ w, a<n) (hm : ∀ t<n, m t=count t w) :
    FiniteCoverTrace n C isCover B L K (startFinite n m) w c prof ↔
      c=actualObjective C B H [] w ∧ prof=wordCoverProfile isCover H [] w := by
  constructor
  · intro h
    exact (CoverTrace.acceptance_iff C isCover B H L K hL hK w c prof).mp
      ⟨_,start_fresh n m,h.coverTrace⟩
  · rintro ⟨hc,hs⟩
    rw [hc,hs,← concrete_start n m w hm]
    exact (concrete_coverTrace C isCover B H L K hL hK [] w).finiteCoverTrace n hword
      (concrete_supported n [] w (by simp) hword)

theorem finite_typed_cover_acceptance {α : Type} (lab : α → Nat) (A : α → α → Bool)
    (H : Nat → Nat → Bool) (hh : homogeneous lab A H) (C isCover : Nat → Bool) (B : Bool)
    (L K : Nat → List Nat) (hL : exactLists H L) (hK : exactLists (restrictedAdj isCover H) K)
    (vertices : List α) (n : Nat) (w : List Nat) (hn : vertices.Nodup)
    (c : Nat) (prof : CoverProfile) (hword : ∀ a ∈ w, a<n) :
    ((∀ t, count t (vertices.map lab) = count t w) ∧
      FiniteCoverTrace n C isCover B L K (startFinite n (fun t => count t (vertices.map lab)))
        w c prof) ↔
    ∃ order : List α, vertices.Perm order ∧ order.map lab = w ∧
      physicalObjective C B A lab [] order = c ∧
      physicalCoverProfile lab A isCover [] order = prof := by
  rw [← typed_cover_acceptance_iff lab A H hh C isCover B L K hL hK vertices w hn c prof]
  constructor
  · rintro ⟨hm,ht⟩
    exact ⟨hm,_,start_fresh n _,ht.coverTrace⟩
  · rintro ⟨hm,q,hp,ht⟩
    refine ⟨hm,?_⟩
    apply (finite_cover_acceptance_iff n C isCover B H L K hL hK _ w c prof
      hword (fun t _ => hm t)).mpr
    exact ⟨ht.costTrace.objective H hL [] hp,ht.profile H hK [] hp⟩

#print axioms FiniteCoverTrace.coverTrace
#print axioms CoverTrace.finiteCoverTrace
#print axioms start_fresh
#print axioms concrete_supported
#print axioms concrete_start
#print axioms finite_cover_acceptance_iff
#print axioms finite_typed_cover_acceptance
end ParityAutomaton
