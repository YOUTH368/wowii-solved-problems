/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

open scoped BigOperators

namespace CNNonDyadic

/-- Exact relationship between ordinary addition and exclusive-or. -/
theorem add_eq_xor_add_twice_land (a b : ℕ) :
    a+b = (a ^^^ b) + 2*(a &&& b) := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit x a ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit y b _ =>
      rw [Nat.xor_bit, Nat.land_bit]
      cases x <;> cases y <;> simp [Nat.bit_val] <;> have h := ih b <;> omega

private theorem two_bits (t : ℕ) (ht : 0 < t) (hpow : ¬∃ k : ℕ, t = 2^k) :
    ∃ i j, i < j ∧ t.testBit i = true ∧ t.testBit j = true := by
  by_contra h
  have hl : t.testBit t.log2 = true := Nat.testBit_log2 (by omega)
  apply hpow
  refine ⟨t.log2,Nat.eq_of_testBit_eq fun k => ?_⟩
  by_cases hk : t.log2 = k
  · subst k
    simpa using hl
  · rw [Nat.testBit_two_pow_of_ne hk]
    cases hb : t.testBit k
    · rfl
    · exact False.elim (h (by
        rcases lt_or_gt_of_ne hk with hh|hh
        · exact ⟨_,_,hh,hl,hb⟩
        · exact ⟨_,_,hh,hb,hl⟩))

/-- The three ordinary Nim heap sizes used in the counterexample. -/
theorem non_dyadic_triple (t : ℕ) (ht : 0 < t) (hpow : ¬∃ k : ℕ, t = 2^k) :
    ∃ a b c : ℕ, a ^^^ b ^^^ c = 0 ∧ (t*a) ^^^ (t*b) ^^^ (t*c) ≠ 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_bits t ht hpow
  let d := j-i
  have hd : 0 < d := by omega
  have hd2 : 0 < 2^d := by positivity
  have heven : Even (2^d : ℕ) := by
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [he,pow_succ]
    exact ⟨2^e,by omega⟩
  have hab : 1 ^^^ 2^d = 1+2^d := by
    rw [Nat.xor_comm, Nat.xor_one_of_even heven, Nat.add_comm]
  refine ⟨1,2^d,1+2^d,by rw [hab,Nat.xor_self],?_⟩
  have hj' : (t*2^d).testBit j = true := by
    rw [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
    have he : j-d=i := by omega
    simp [he,hi,show d ≤ j by omega]
  have hand : (t &&& (t*2^d)) ≠ 0 := by
    intro h
    have hh : (t &&& (t*2^d)).testBit j = true := by
      rw [Nat.testBit_land,hj,hj']
      rfl
    simp [h] at hh
  intro false_zero
  rw [mul_one,mul_add,mul_one] at false_zero
  have heq : t ^^^ (t*2^d) = t+t*2^d := by
    by_contra hne
    exact (Nat.xor_ne_zero_iff.mpr hne) false_zero
  have hsum := add_eq_xor_add_twice_land t (t*2^d)
  omega

end CNNonDyadic

#print axioms CNNonDyadic.non_dyadic_triple
namespace CNNonDyadic

abbrev Position (n : ℕ) := Fin n → ℕ

def SameOrAdjacent (n i j : ℕ) : Prop :=
  i = j ∨ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j+1=n) ∨ (j = 0 ∧ i+1=n)

def Legal {n : ℕ} (p q : Position n) : Prop :=
  (∀ k, q k ≤ p k) ∧ ∃ i j : Fin n, q i < p i ∧
    SameOrAdjacent n i.val j.val ∧ ∀ k, k ≠ i → k ≠ j → q k = p k

def total {n : ℕ} (p : Position n) : ℕ := ∑ i, p i

theorem decrease {n : ℕ} {p q : Position n} (h : Legal p q) : total q < total p := by
  obtain ⟨hle,i,_,hlt,_,_⟩ := h
  exact Finset.sum_lt_sum (fun k _ => hle k) ⟨i,Finset.mem_univ _,hlt⟩

def Losing {n : ℕ} (p : Position n) : Prop :=
  ∀ (q : Position n) (_ : Legal p q), ¬ Losing q
termination_by total p
decreasing_by exact decrease ‹Legal p q›

theorem losing_iff {n : ℕ} (p : Position n) : Losing p ↔ ∀ q, Legal p q → ¬ Losing q := by
  rw [Losing]

theorem same_symm {n i j : ℕ} (h : SameOrAdjacent n i j) : SameOrAdjacent n j i := by
  unfold SameOrAdjacent at *
  omega


private theorem xor_zero_eq {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  by_contra hne
  exact (Nat.xor_ne_zero_iff.mpr hne) h

private theorem nim_form₁ {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) :
    a = b ^^^ c := xor_zero_eq (Nat.xor_assoc a b c ▸ h)

private theorem nim_form₂ {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) :
    b = c ^^^ a := by
  apply nim_form₁
  convert h using 1
  ac_rfl

private theorem nim_form₃ {a b c : ℕ} (h : a ^^^ b ^^^ c = 0) :
    c = a ^^^ b := (xor_zero_eq h).symm

def Supported {n : ℕ} (p : Position n) (a b c : Fin n) : Prop :=
  ∀ j, j ≠ a → j ≠ b → j ≠ c → p j = 0

private theorem supported_of_move {n : ℕ} {p q : Position n} {a b c : Fin n}
    (hp : Supported p a b c) (hl : Legal p q) : Supported q a b c :=
  fun j ha hb hc => Nat.eq_zero_of_le_zero (hp j ha hb hc ▸ hl.1 j)

private theorem singleton_update {n : ℕ} (p : Position n) (i : Fin n) {k : ℕ}
    (hk : k < p i) : Legal p (Function.update p i k) := by
  refine ⟨?_,i,i,by simpa using hk,Or.inl rfl,?_⟩
  · intro j
    by_cases he : j=i
    · subst j; simpa using hk.le
    · simp [Function.update_of_ne he]
  · intro j hj _
    exact Function.update_of_ne hj _ _

private theorem legal_isolated {n : ℕ} {a b c : Fin n} {p q : Position n}
    (hp : Supported p a b c) (hl : Legal p q)
    (hab : ¬ SameOrAdjacent n a.val b.val)
    (hac : ¬ SameOrAdjacent n a.val c.val)
    (hbc : ¬ SameOrAdjacent n b.val c.val) :
    (q a < p a ∧ q b = p b ∧ q c = p c) ∨
    (q a = p a ∧ q b < p b ∧ q c = p c) ∨
    (q a = p a ∧ q b = p b ∧ q c < p c) := by
  obtain ⟨hle,i,j,hlt,hnear,hfix⟩ := hl
  have hi : i=a ∨ i=b ∨ i=c := by
    by_contra hm
    push Not at hm
    have hzero := hp i hm.1 hm.2.1 hm.2.2
    omega
  have hn {u v : Fin n} (h : ¬ SameOrAdjacent n u.val v.val) : u ≠ v := by
    intro he
    apply h
    exact Or.inl (congrArg Fin.val he)
  have diff {u : Fin n} (h : ¬ SameOrAdjacent n i.val u.val) : q u = p u := by
    apply hfix u (hn (fun he => h (same_symm he)))
    intro h'
    subst u
    exact h hnear
  rcases hi with (rfl | rfl | rfl)
  · exact Or.inl ⟨hlt,diff hab,diff hac⟩
  · exact Or.inr (Or.inl ⟨diff (fun h => hab (same_symm h)),hlt,diff hbc⟩)
  · exact Or.inr (Or.inr ⟨diff (fun h => hac (same_symm h)),diff (fun h => hbc (same_symm h)),hlt⟩)

theorem losing_isolated_triple {n : ℕ} {a b c : Fin n}
    (hab : ¬ SameOrAdjacent n a.val b.val)
    (hac : ¬ SameOrAdjacent n a.val c.val)
    (hbc : ¬ SameOrAdjacent n b.val c.val)
    (p : Position n) (hp : Supported p a b c) :
    Losing p ↔ p a ^^^ p b ^^^ p c = 0 := by
  have hn {u v : Fin n} (h : ¬ SameOrAdjacent n u.val v.val) : u ≠ v := by
    intro he
    apply h
    exact Or.inl (congrArg Fin.val he)
  have hab' := hn hab
  have hac' := hn hac
  have hbc' := hn hbc
  induction h : total p using Nat.strong_induction_on generalizing p with
  | h m ih =>
    have following (q : Position n) (hl : Legal p q) :
        Losing q ↔ q a ^^^ q b ^^^ q c = 0 :=
      ih _ ((decrease hl).trans_eq h) q (supported_of_move hp hl) rfl
    rw [losing_iff]
    constructor
    · intro hl
      by_contra hne
      rcases Nat.xor_trichotomy hne with hlt|hlt|hlt
      · let q := Function.update p a (p b ^^^ p c)
        have move : Legal p q := singleton_update p a hlt
        apply hl q move
        apply (following q move).mpr
        simp [q,hab'.symm,hac'.symm,Nat.xor_assoc]
        rw [Nat.xor_comm (p b) (p c), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · let q := Function.update p b (p c ^^^ p a)
        have move : Legal p q := singleton_update p b hlt
        apply hl q move
        apply (following q move).mpr
        simp [q,hab',hbc'.symm,← Nat.xor_assoc]
        rw [Nat.xor_comm (p a) (p c), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · let q := Function.update p c (p a ^^^ p b)
        have move : Legal p q := singleton_update p c hlt
        apply hl q move
        apply (following q move).mpr
        simp [q,hac',hbc']
    · intro h0 q move hq
      have q0 := (following q move).mp hq
      rcases legal_isolated hp move hab hac hbc with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
      · have h₁ := nim_form₁ h0
        have h₂ := nim_form₁ q0
        rw [hb,hc,← h₁] at h₂
        omega
      · have h₁ := nim_form₂ h0
        have h₂ := nim_form₂ q0
        rw [ha,hc,← h₁] at h₂
        omega
      · have h₁ := nim_form₃ h0
        have h₂ := nim_form₃ q0
        rw [ha,hb,← h₁] at h₂
        omega

/-- For fixed circular adjacent-pair Nim with at least six heaps, every
positive integer multiplier that is not a power of two fails to preserve losing positions. -/
theorem dilation_counterexample_every_non_dyadic (n t : ℕ) (hn : 6 ≤ n)
    (ht : 0 < t) (hpow : ¬∃ k : ℕ, t = 2^k) :
    ∃ p : Position n, Losing p ∧ ¬ Losing (fun i => t*p i) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  let c : Fin n := ⟨4,by omega⟩
  have hab : ¬ SameOrAdjacent n a.val b.val := by
    unfold SameOrAdjacent
    dsimp [a,b]
    omega
  have hac : ¬ SameOrAdjacent n a.val c.val := by
    unfold SameOrAdjacent
    dsimp [a,c]
    omega
  have hbc : ¬ SameOrAdjacent n b.val c.val := by
    unfold SameOrAdjacent
    dsimp [b,c]
    omega
  obtain ⟨x,y,z,h₁,h₂⟩ := non_dyadic_triple t ht hpow
  let p : Position n := fun i => if i = a then x else if i = b then y else if i = c then z else 0
  have hp : Supported p a b c := by
    intro i ha hb hc
    simp [p,ha,hb,hc]
  have hp' : Supported (fun i => t*p i) a b c := by
    intro i ha hb hc
    simp [hp i ha hb hc]
  have hba : b ≠ a := by
    intro he
    have ht := congrArg Fin.val he
    simp [a,b] at ht
  have hca : c ≠ a := by
    intro he
    have ht := congrArg Fin.val he
    simp [a,c] at ht
  have hcb : c ≠ b := by
    intro he
    have ht := congrArg Fin.val he
    simp [b,c] at ht
  refine ⟨p,(losing_isolated_triple hab hac hbc p hp).mpr ?_,?_⟩
  · simpa [p,hba,hca,hcb] using h₁
  · intro hlose
    have hh := (losing_isolated_triple hab hac hbc _ hp').mp hlose
    exact h₂ (by simpa [p,hba,hca,hcb] using hh)

end CNNonDyadic

#print axioms CNNonDyadic.dilation_counterexample_every_non_dyadic
