import ParityFiveState
import Mathlib.Data.List.Count
set_option warningAsError true
set_option maxHeartbeats 0

namespace ParityFiveState
open St
variable {ι : Type*} [DecidableEq ι]

/-- Labelled walk to the all-exhausted target, without a legality filter. -/
inductive CountWalk (n : ι→ℕ) : (ι→St) → List ι → Prop where
  | stop : CountWalk n (fun _=>exhausted) []
  | cons {s t w} (i : ι) :
      Step (n i) (s i) (t i) →
      (∀ j, j≠i → t j=s j) →
      CountWalk n t w → CountWalk n s (i::w)

theorem step_target_ne_untouched {n : ℕ} {s t : St}
    (h : Step n s t) : t≠untouched := by
  cases h <;> decide

theorem project_suffix {n : ι→ℕ} {s : ι→St} {w : List ι}
    (h : CountWalk n s w) (i : ι) : Tail (n i) (s i) (w.count i) := by
  induction h with
  | stop => exact Tail.stop
  | @cons s t w j hs ho hw ih =>
    by_cases hji : j=i
    · subst j
      simpa [List.count_cons] using Tail.cons hs ih
    · have hi : i≠j := Ne.symm hji
      simpa [List.count_cons,hji,hi,ho i hi] using ih

/-- At any suffix whose untouched indicators agree with the exact count,
the entire state's encoding is forced: the automaton cannot fabricate a
premature last/empty or parity status. -/
theorem countWalk_state_correct {n : ι→ℕ} {s : ι→St} {w : List ι}
    (h : CountWalk n s w) (hn : ∀ i,0<n i)
    (hc : ∀ i,w.count i≤n i) (hU : ∀ i,s i=untouched ↔ w.count i=n i) :
    ∀ i,s i=encode (n i) (w.count i) := by
  intro i
  exact tail_forces_encode (hn i) (hc i) (project_suffix h i) (hU i)

theorem countWalk_step_invariant {n : ι→ℕ} {s t : ι→St} {w : List ι} {i : ι}
    (hs : Step (n i) (s i) (t i)) (ho : ∀ j,j≠i→t j=s j)
    (hc : ∀ j,(i::w).count j≤n j) (hU : ∀ j,s j=untouched ↔ (i::w).count j=n j) :
    (∀ j,w.count j≤n j) ∧ (∀ j,t j=untouched ↔ w.count j=n j) := by
  constructor
  · intro j
    have h := hc j
    by_cases he : i=j <;> simp_all [List.count_cons]; omega
  · intro j
    by_cases he : j=i
    · subst j
      have hh := step_target_ne_untouched hs
      have h := hc i
      simp at h
      simp [hh,show w.count i≠n i by omega]
    · have hi : i≠j := Ne.symm he
      rw [ho j he,hU j]
      simp [hi]

/-- A walk carrying the truthful count encoding at every step. -/
inductive SoundCountWalk (n : ι→ℕ) : (ι→St) → List ι → Prop where
  | stop : SoundCountWalk n (fun _=>exhausted) []
  | cons {s t w} (i : ι) :
      (∀ j,s j=encode (n j) ((i::w).count j)) →
      Step (n i) (s i) (t i) →
      (∀ j,j≠i→t j=s j) →
      SoundCountWalk n t w → SoundCountWalk n s (i::w)

theorem acceptedWalk_all_states_correct {n : ι→ℕ} {s : ι→St} {w : List ι}
    (h : CountWalk n s w) (hn : ∀ i,0<n i)
    (hc : ∀ i,w.count i≤n i) (hU : ∀ i,s i=untouched ↔ w.count i=n i) :
    SoundCountWalk n s w := by
  induction h with
  | stop => exact SoundCountWalk.stop
  | @cons s t w i hs ho hw ih =>
    have hcur := countWalk_state_correct (CountWalk.cons i hs ho hw) hn hc hU
    obtain ⟨hc',hU'⟩ := countWalk_step_invariant hs ho hc hU
    exact SoundCountWalk.cons i hcur hs ho (ih hc' hU')

theorem exact_letter_walk_sound {n : ι→ℕ} {w : List ι}
    (h : CountWalk n (fun _=>untouched) w) (hn : ∀ i,0<n i)
    (hc : ∀ i,w.count i=n i) :
    SoundCountWalk n (fun _=>untouched) w := by
  apply acceptedWalk_all_states_correct h hn
  · intro i; rw [hc i]
  · intro i; simp [hc i]

#print axioms step_target_ne_untouched
#print axioms project_suffix
#print axioms countWalk_state_correct
#print axioms countWalk_step_invariant
#print axioms acceptedWalk_all_states_correct
#print axioms exact_letter_walk_sound
end ParityFiveState
