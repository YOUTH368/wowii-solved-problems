import Lean
namespace TwinCoverParity
def sig (a b : Nat) : Bool × Bool × Bool :=
  (a % 2 == 1, a == 0, b == 0)
def combine (s t : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor s.1 t.1, s.2.1 && t.2.1, s.2.2 && t.2.2)
theorem sig_add (a b c d : Nat) :
    sig (a+c) (b+d) = combine (sig a b) (sig c d) := by
  have hpar : ((a+c)%2 == 1) = xor (a%2 == 1) (c%2 == 1) := by
    by_cases ha : a % 2 = 1 <;> by_cases hc : c % 2 = 1
    · have h : (a+c)%2=0 := by omega
      simp [ha,hc,h]
    · have h : (a+c)%2=1 := by omega
      have hc0 : c%2=0 := by omega
      simp [ha,hc0,h]
    · have h : (a+c)%2=1 := by omega
      have ha0 : a%2=0 := by omega
      simp [ha0,hc,h]
    · have h : (a+c)%2=0 := by omega
      have hc0 : c%2=0 := by omega
      have ha0 : a%2=0 := by omega
      simp [ha0,hc0,h]
  have hz (x y : Nat) : ((x+y)==0) = ((x==0) && (y==0)) := by
    by_cases hx : x=0
    · subst x
      simp
    · have hx' : (x==0)=false := by simp [hx]
      have hs' : ((x+y)==0)=false := by simp [hx]
      rw [hx',hs']
      rfl
  simp [sig,combine,hpar,hz]

def pref (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => pref f n + f n
def interval (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n+1 => interval f a n + f (a+n)
theorem interval_diff (f : Nat → Int) (a n : Nat) :
    interval f a n = pref f (a+n) - pref f a := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [interval, Nat.add_succ, pref, ih]
    omega

def scan (d p : Nat → Int) : Nat → Int
  | 0 => d 0 - p 0
  | q+1 => min (scan d p q) (d (q+1) - p (q+1))
theorem scan_lower (d p : Nat → Int) (q a : Nat) (ha : a ≤ q) :
    scan d p q ≤ d a - p a := by
  induction q with
  | zero => have : a=0 := by omega
            subst a
            simp [scan]
  | succ q ih =>
    by_cases hh : a ≤ q
    · exact Int.le_trans (Int.min_le_left ..) (ih hh)
    · have : a=q+1 := by omega
      subst a
      exact Int.min_le_right ..
theorem scan_attained (d p : Nat → Int) (q : Nat) :
    ∃ a ≤ q, scan d p q = d a - p a := by
  induction q with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ q ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases h : scan d p q ≤ d (q+1) - p (q+1)
    · refine ⟨a, by omega, ?_⟩
      rw [scan, Int.min_eq_left h, he]
    · have h' : d (q+1) - p (q+1) ≤ scan d p q := by omega
      refine ⟨q+1, Nat.le_refl _, ?_⟩
      rw [scan, Int.min_eq_right h']
def sigPenalty (B : Bool) (s : Bool × Bool × Bool) : Bool :=
  !s.1 && !s.2.1 && (!B || !s.2.2)
def actualPenalty (B : Bool) (a b : Nat) : Bool :=
  (a % 2 == 0) && !(a == 0) && (!B || !(b == 0))
theorem signature_penalty (B : Bool) (a b : Nat) :
    sigPenalty B (sig a b) = actualPenalty B a b := by
  by_cases ha : a % 2 = 0
  · simp [sigPenalty, actualPenalty, sig, ha]
  · have ha1 : a % 2 = 1 := by omega
    simp [sigPenalty, actualPenalty, sig, ha1]
def sigSum (xs : List (Nat × Nat)) : Bool × Bool × Bool :=
  match xs with
  | [] => sig 0 0
  | x :: xs => combine (sig x.1 x.2) (sigSum xs)
def inSum : List (Nat × Nat) → Nat
  | [] => 0
  | x::xs => x.1 + inSum xs
def outSum : List (Nat × Nat) → Nat
  | [] => 0
  | x::xs => x.2 + outSum xs
theorem sigSum_correct (xs : List (Nat × Nat)) :
    sigSum xs = sig (inSum xs) (outSum xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sigSum, inSum, outSum, ih, sig_add]

theorem sigSum_penalty (B : Bool) (xs : List (Nat × Nat)) :
    sigPenalty B (sigSum xs) = actualPenalty B (inSum xs) (outSum xs) := by
  rw [sigSum_correct, signature_penalty]

theorem gap_min_exact (d f : Nat → Int) (q : Nat) :
    (∀ a ≤ q, scan d (pref f) q + pref f q ≤
      d a + interval f a (q-a)) ∧
    (∃ a ≤ q, scan d (pref f) q + pref f q =
      d a + interval f a (q-a)) := by
  constructor
  · intro a ha
    have h := scan_lower d (pref f) q a ha
    have he : a+(q-a)=q := Nat.add_sub_of_le ha
    rw [interval_diff, he]
    omega
  · obtain ⟨a,ha,h⟩ := scan_attained d (pref f) q
    refine ⟨a,ha,?_⟩
    have he : a+(q-a)=q := Nat.add_sub_of_le ha
    rw [interval_diff, he]
    omega

#print axioms gap_min_exact
#print axioms signature_penalty
#print axioms sigSum_correct
#print axioms sigSum_penalty
#print axioms sig_add
#print axioms interval_diff
#print axioms scan_lower
#print axioms scan_attained
end TwinCoverParity
