/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
namespace MultipartiteParity

/-- Number of odd part sizes, including zero parts as even. -/
def oddParts : List ℕ → ℕ
  | [] => 0
  | a::s => a%2 + oddParts s

/-- Number of nonempty parts. -/
def activeParts : List ℕ → ℕ
  | [] => 0
  | a::s => (if a=0 then 0 else 1) + activeParts s

theorem oddParts_append (l r : List ℕ) : oddParts (l++r)=oddParts l+oddParts r := by
  induction l with
  | nil => simp [oddParts]
  | cons a l ih => simp [oddParts,ih,Nat.add_assoc]

theorem activeParts_append (l r : List ℕ) : activeParts (l++r)=activeParts l+activeParts r := by
  induction l with
  | nil => simp [activeParts]
  | cons a l ih => simp [activeParts,ih,Nat.add_assoc]

theorem oddParts_le_active (s : List ℕ) : oddParts s ≤ activeParts s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change a%2+oddParts s ≤ (if a=0 then 0 else 1)+activeParts s
    split <;> omega

theorem activeParts_le_sum (s : List ℕ) : activeParts s ≤ s.sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (if a=0 then 0 else 1)+activeParts s ≤ a+s.sum
    split <;> omega

theorem sum_mod_two (s : List ℕ) : s.sum%2=oddParts s%2 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (a+s.sum)%2=(a%2+oddParts s)%2
    omega

/-- Reverse deletion of a vertex in a nonempty part sees exactly the vertices
of the other parts. An A-violation is positive even remaining degree. -/
def bad (degree : ℕ) : ℕ := if degree=0 ∨ degree%2=1 then 0 else 1

/-- Potential for the exact minimum of A-violations. -/
def potential (s : List ℕ) : ℕ :=
  if activeParts s ≤ 1 then 0 else if oddParts s=0 then 1 else (oddParts s-1)/2

/-- A complete reverse deletion, with the exact total count of A-violations.
Each step deletes one vertex from a nonempty part (zero entries retained). -/
inductive Deletion : List ℕ → ℕ → Prop
  | done {s} (hz : s.sum=0) : Deletion s 0
  | step (l r : List ℕ) (a k : ℕ) :
      Deletion (l++a::r) k → Deletion (l++(a+1)::r) (k+bad (l.sum+r.sum))

/-- Arithmetic lower-bound invariant for every one-vertex deletion. -/
theorem potential_step_le (l r : List ℕ) (a : ℕ) :
    potential (l++(a+1)::r) ≤ bad (l.sum+r.sum)+potential (l++a::r) := by
  have hl := activeParts_le_sum l
  have hr := activeParts_le_sum r
  have hpl := oddParts_le_active l
  have hpr := oddParts_le_active r
  have hml := sum_mod_two l
  have hmr := sum_mod_two r
  simp only [potential,bad,oddParts_append,oddParts,activeParts_append,activeParts,
    Nat.add_eq_zero_iff,show ¬ a+1=0 by omega,if_false]
  split_ifs <;> omega

/-- If there is an odd part, expose a positive odd part. -/
theorem exists_odd_part (s : List ℕ) (h : 0 < oddParts s) :
    ∃ l r : List ℕ,∃ a : ℕ, s=l++(a+1)::r ∧ (a+1)%2=1 := by
  induction s with
  | nil => simp [oddParts] at h
  | cons x s ih =>
    by_cases hx : x%2=1
    · refine ⟨[],s,x-1,?_,?_⟩
      · simp only [List.nil_append,List.cons.injEq,and_true]; omega
      · omega
    · have hs : 0 < oddParts s := by simp [oddParts] at h; omega
      obtain ⟨l,r,a,hs',ha⟩ := ih hs
      exact ⟨x::l,r,a,by simp [hs'],ha⟩

/-- If active parts outnumber odd parts, expose a positive even part. -/
theorem exists_even_part (s : List ℕ) (h : oddParts s < activeParts s) :
    ∃ l r : List ℕ,∃ a : ℕ, s=l++(a+1)::r ∧ (a+1)%2=0 := by
  induction s with
  | nil => simp [oddParts,activeParts] at h
  | cons x s ih =>
    by_cases hx : 0 < x ∧ x%2=0
    · refine ⟨[],s,x-1,?_,?_⟩
      · simp only [List.nil_append,List.cons.injEq,and_true]; omega
      · omega
    · have hs : oddParts s < activeParts s := by
        simp only [oddParts,activeParts] at h
        split at h <;> omega
      obtain ⟨l,r,a,hs',ha⟩ := ih hs
      exact ⟨x::l,r,a,by simp [hs'],ha⟩

/-- If total size is positive, expose some nonempty part. -/
theorem exists_positive_part (s : List ℕ) (h : 0 < s.sum) :
    ∃ l r : List ℕ,∃ a : ℕ, s=l++(a+1)::r := by
  induction s with
  | nil => simp at h
  | cons x s ih =>
    by_cases hx : 0 < x
    · exact ⟨[],s,x-1,by simp; omega⟩
    · have hs : 0 < s.sum := by simp at h; omega
      obtain ⟨l,r,a,hs'⟩ := ih hs
      exact ⟨x::l,r,a,by simp [hs']⟩

/-- On an edgeless state, every legal deletion has zero cost. -/
theorem edgeless_step_eq (l r : List ℕ) (a : ℕ)
    (h : activeParts (l++(a+1)::r) ≤ 1) :
    potential (l++(a+1)::r)=bad (l.sum+r.sum)+potential (l++a::r) := by
  have hn : activeParts l+activeParts r=0 := by
    simp only [activeParts_append,activeParts,show ¬ a+1=0 by omega,if_false] at h
    omega
  have zero_active_sum (s : List ℕ) (hs : activeParts s=0) : s.sum=0 := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [activeParts] at hs
      split at hs <;> simp_all [List.sum_cons]
  have hl := zero_active_sum l (by omega)
  have hr := zero_active_sum r (by omega)
  have hA : activeParts (l++a::r) ≤ 1 := by
    simp only [activeParts_append,activeParts]
    split <;> omega
  unfold potential
  rw [if_pos h,if_pos hA,bad]
  simp [hl,hr]

/-- In a non-edgeless state, choose an odd part whenever there are at least
 two odd parts; choose a nonempty even part for 0 or 1 odd parts. This is
 exactly the potential-preserving optimal rule. -/
theorem nonedgeless_choice_step_eq (l r : List ℕ) (a : ℕ)
    (h : 1 < activeParts (l++(a+1)::r))
    (hchoose : if oddParts (l++(a+1)::r) ≤ 1 then (a+1)%2=0 else (a+1)%2=1) :
    potential (l++(a+1)::r)=bad (l.sum+r.sum)+potential (l++a::r) := by
  have hl := activeParts_le_sum l
  have hr := activeParts_le_sum r
  have hpl := oddParts_le_active l
  have hpr := oddParts_le_active r
  have hml := sum_mod_two l
  have hmr := sum_mod_two r
  simp only [potential,bad,oddParts_append,oddParts,activeParts_append,activeParts,
    show ¬ a+1=0 by omega,if_false] at h hchoose ⊢
  split_ifs at hchoose ⊢ <;> omega

/-- Every state has a reverse deletion attaining the potential. -/
theorem deletion_attains_potential (s : List ℕ) : Deletion s (potential s) := by
  have hmain : ∀ n : ℕ, ∀ l : List ℕ, l.sum=n → Deletion l (potential l) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      by_cases hz : n=0
      · have hS : s.sum=0 := hs.trans hz
        have ha := activeParts_le_sum s
        have hp : potential s=0 := by simp [potential,show activeParts s ≤ 1 by omega]
        rw [hp]
        exact Deletion.done hS
      · have hpos : 0 < s.sum := by omega
        by_cases he : activeParts s ≤ 1
        · obtain ⟨l,r,a,rfl⟩ := exists_positive_part s hpos
          rw [edgeless_step_eq l r a he, Nat.add_comm (bad (l.sum+r.sum)) (potential (l++a::r))]
          apply Deletion.step
          apply ih ((l++a::r).sum) (by simp_all [List.sum_append]; omega) _ rfl
        · by_cases hp : oddParts s ≤ 1
          · obtain ⟨l,r,a,rfl,hEven⟩ := exists_even_part s (by omega)
            have hEq := nonedgeless_choice_step_eq l r a (by omega) (by simp [hp,hEven])
            rw [hEq,Nat.add_comm (bad (l.sum+r.sum)) (potential (l++a::r))]
            apply Deletion.step
            exact ih ((l++a::r).sum) (by simp_all [List.sum_append]; omega) _ rfl
          · obtain ⟨l,r,a,rfl,hOdd⟩ := exists_odd_part s (by omega)
            have hEq := nonedgeless_choice_step_eq l r a (by omega) (by simp [hp,hOdd])
            rw [hEq,Nat.add_comm (bad (l.sum+r.sum)) (potential (l++a::r))]
            apply Deletion.step
            exact ih ((l++a::r).sum) (by simp_all [List.sum_append]; omega) _ rfl
  exact hmain s.sum s rfl

/-- No reverse deletion has fewer violations than the potential. -/
theorem deletion_lower {s : List ℕ} {k : ℕ} (h : Deletion s k) : potential s ≤ k := by
  induction h with
  | @done s hz =>
    have hA := activeParts_le_sum s
    simp [potential,show activeParts s ≤ 1 by omega]
  | step l r a k h ih =>
    exact (potential_step_le l r a).trans (by omega)

/-- Exact minimum number of Type-A violations in the finite multiplicity
model of a complete multipartite graph. -/
theorem exact_min_violations (s : List ℕ) :
    Deletion s (potential s) ∧ ∀ k, Deletion s k → potential s ≤ k :=
  ⟨deletion_attains_potential s,fun _ h=>deletion_lower h⟩

/-- Existence of a zero-violation deletion iff the graph is edgeless or has
one or two odd-sized parts. -/
theorem typeA_classification (s : List ℕ) :
    Deletion s 0 ↔ activeParts s ≤ 1 ∨ oddParts s=1 ∨ oddParts s=2 := by
  constructor
  · intro h
    have hP := deletion_lower h
    unfold potential at hP
    split_ifs at hP <;> omega
  · intro h
    have hp : potential s=0 := by
      unfold potential
      split_ifs <;> omega
    rw [←hp]
    exact deletion_attains_potential s

#print axioms potential_step_le
#print axioms deletion_attains_potential
#print axioms deletion_lower
#print axioms exact_min_violations
#print axioms typeA_classification
end MultipartiteParity
