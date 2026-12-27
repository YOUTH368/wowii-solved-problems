import Lean
namespace ParityAutomaton

structure Flags where
  parity : Bool
  seen : Bool
  live : Bool
deriving DecidableEq

abbrev State := Nat → Flags

def step (q r : State) (a : Nat) : Prop :=
  ∀ t, if t = a then
   (q t).live = true ∧ (r t).seen = true ∧ (r t).parity = !(q t).parity
  else r t = q t

def trace : State → List Nat → Prop
  | q, [] => ∀ t, (q t).live = false
  | q, a::as => ∃ r, step q r a ∧ trace r as

def count (t : Nat) (xs : List Nat) : Nat := xs.countP (· == t)

theorem count_cons_eq (t : Nat) (xs : List Nat) : count t (t::xs) = count t xs + 1 := by
  simp [count]

theorem count_cons_ne (a t : Nat) (xs : List Nat) (h : a ≠ t) :
    count t (a::xs) = count t xs := by
  simp [count,h]

theorem count_append (t : Nat) (xs ys : List Nat) :
    count t (xs ++ ys) = count t xs + count t ys := by
  simp [count]

theorem live_exact (q : State) (xs : List Nat) (h : trace q xs) (t : Nat) :
    (q t).live = (count t xs != 0) := by
  induction xs generalizing q with
  | nil => simpa [trace,count] using h t
  | cons a as ih =>
    obtain ⟨r,hs,ht⟩ := h
    by_cases he : t=a
    · subst t
      have hp : (q a).live = true ∧ (r a).seen = true ∧ (r a).parity = !(q a).parity := by simpa using hs a
      simp [hp.1,count_cons_eq]
    · have hr : r t = q t := by simpa [he] using hs t
      rw [count_cons_ne a t as (Ne.symm he), ← hr]
      exact ih r ht

def pastExact (q : State) (xs : List Nat) : Prop :=
  ∀ t, (q t).seen = (count t xs != 0) ∧
     (q t).parity = (count t xs % 2 == 1)

theorem fresh_exact (q : State) (h : ∀ t, (q t).seen=false ∧ (q t).parity=false) :
    pastExact q [] := by
  intro t
  simpa [count] using h t

theorem nat_toggle (n : Nat) :
    ((n+1)%2 == 1) = !(n%2 == 1) := by
  by_cases h : n%2=1
  · have h' : (n+1)%2=0 := by omega
    simp [h,h']
  · have h0 : n%2=0 := by omega
    have h' : (n+1)%2=1 := by omega
    simp [h0,h']

theorem past_step_exact (q r : State) (xs : List Nat) (a : Nat)
    (hp : pastExact q xs) (hs : step q r a) : pastExact r (xs++[a]) := by
  intro t
  rw [count_append]
  by_cases he : t=a
  · subst t
    have hh : (q a).live = true ∧ (r a).seen = true ∧ (r a).parity = !(q a).parity := by simpa using hs a
    have hc : count a [a]=1 := by simp [count]
    rw [hc]
    constructor
    · simpa using hh.2.1
    · rw [hh.2.2,(hp a).2, nat_toggle]
  · have hh : r t=q t := by simpa [he] using hs t
    have hc : count t [a]=0 := by simp [count, Ne.symm he]
    rw [hh,hc,Nat.add_zero]
    exact hp t

def fullExact (q : State) (past future : List Nat) : Prop :=
  pastExact q past ∧ ∀ t, (q t).live = (count t future != 0)

theorem current_exact (q : State) (past future : List Nat)
    (hp : pastExact q past) (ht : trace q future) :
    fullExact q past future := ⟨hp,live_exact q future ht⟩

theorem consume_exact (q r : State) (past future : List Nat) (a : Nat)
    (hp : pastExact q past) (hs : step q r a) (ht : trace r future) :
    fullExact r (past ++ [a]) future :=
  current_exact r _ _ (past_step_exact q r past a hp hs) ht

def concrete (past future : List Nat) : State :=
  fun t => ⟨count t past % 2 == 1, count t past != 0, count t future != 0⟩

theorem concrete_past (past future : List Nat) : pastExact (concrete past future) past := by
  intro t; exact ⟨rfl,rfl⟩

theorem concrete_step (past future : List Nat) (a : Nat) :
    step (concrete past (a::future)) (concrete (past++[a]) future) a := by
  intro t
  by_cases h : t=a
  · subst t
    rw [if_pos rfl]
    simp [concrete,count,nat_toggle]
  · rw [if_neg h]
    have hc : count t [a] = 0 := by simp [count, Ne.symm h]
    simp [concrete,count_append,hc,count_cons_ne a t future (Ne.symm h)]

theorem concrete_trace (past future : List Nat) : trace (concrete past future) future := by
  induction future generalizing past with
  | nil => simp [trace,concrete,count]
  | cons a as ih =>
    exact ⟨concrete (past++[a]) as, concrete_step past as a, ih _⟩

#print axioms live_exact
#print axioms fresh_exact
#print axioms past_step_exact
#print axioms current_exact
#print axioms consume_exact
#print axioms concrete_step
#print axioms concrete_trace
end ParityAutomaton
