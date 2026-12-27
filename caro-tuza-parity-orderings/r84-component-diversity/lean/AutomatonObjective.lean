import AutomatonCost
namespace ParityAutomaton

def localCharge (C : Nat → Bool) (B : Bool) (L : Nat → List Nat)
    (q r : State) (a : Nat) : Nat :=
  if C a && defectFromFlag B (xorParity q (L a)) (!(anySeen q (L a)))
    (!(anyLive r (L a))) then 1 else 0

def actualCharge (C : Nat → Bool) (B : Bool) (H : Nat → Nat → Bool)
    (past future : List Nat) (a : Nat) : Nat :=
  if C a && numericDefect B (past.countP (H a)) (future.countP (H a))
    then 1 else 0

def actualObjective (C : Nat → Bool) (B : Bool) (H : Nat → Nat → Bool)
    (past : List Nat) : List Nat → Nat
  | [] => 0
  | a::as => actualCharge C B H past as a + actualObjective C B H (past++[a]) as

inductive CostTrace (C : Nat → Bool) (B : Bool) (L : Nat → List Nat) :
    State → List Nat → Nat → Prop where
  | nil (q : State) (h : ∀ t, (q t).live = false) : CostTrace C B L q [] 0
  | cons (q r : State) (a : Nat) (as : List Nat) (c : Nat)
      (h : step q r a) (ht : CostTrace C B L r as c) :
      CostTrace C B L q (a::as) (localCharge C B L q r a + c)

theorem CostTrace.trace {C B L q w c} (h : CostTrace C B L q w c) : trace q w := by
  induction h with
  | nil q h => exact h
  | cons q r a as c h ht ih => exact ⟨r,h,ih⟩

def exactLists (H : Nat → Nat → Bool) (L : Nat → List Nat) : Prop :=
  ∀ a, (L a).Nodup ∧ ∀ t, t ∈ L a ↔ H a t = true

theorem localCharge_exact (C : Nat → Bool) (B : Bool) (H : Nat → Nat → Bool)
    (L : Nat → List Nat) (hL : exactLists H L) (q r : State) (a : Nat)
    (past future : List Nat) (hp : pastExact q past) (hf : trace r future) :
    localCharge C B L q r a = actualCharge C B H past future a := by
  unfold localCharge actualCharge
  rw [automaton_defect_exact B q r past future (L a) hp hf (hL a).1
    (H a) (fun t _ => (hL a).2 t) (fun t _ => (hL a).2 t)]

theorem CostTrace.objective {C B L q w c} (h : CostTrace C B L q w c)
    (H : Nat → Nat → Bool) (hL : exactLists H L) (past : List Nat)
    (hp : pastExact q past) : c = actualObjective C B H past w := by
  induction h generalizing past with
  | nil q h => rfl
  | cons q r a as c h ht ih =>
    rw [actualObjective,localCharge_exact C B H L hL q r a past as hp ht.trace,
      ih _ (past_step_exact q r past a hp h)]

theorem concrete_costTrace (C : Nat → Bool) (B : Bool) (H : Nat → Nat → Bool)
    (L : Nat → List Nat) (hL : exactLists H L) (past future : List Nat) :
    CostTrace C B L (concrete past future) future (actualObjective C B H past future) := by
  induction future generalizing past with
  | nil =>
    apply CostTrace.nil
    simp [concrete,count]
  | cons a as ih =>
    rw [actualObjective, ← localCharge_exact C B H L hL
      (concrete past (a::as)) (concrete (past++[a]) as) a past as
      (concrete_past past (a::as)) (concrete_trace (past++[a]) as)]
    exact CostTrace.cons _ _ _ _ _ (concrete_step past as a) (ih _)

#print axioms CostTrace.trace
#print axioms localCharge_exact
#print axioms CostTrace.objective
#print axioms concrete_costTrace
end ParityAutomaton
