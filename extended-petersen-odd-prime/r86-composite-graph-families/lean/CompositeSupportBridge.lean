import CompositeFoldedCounts

namespace CompositeSupportBridge
open Finset
open CompositeFoldedCounts

/-- Translation by 1 turns the count into actual card on positive residues. -/
theorem foldedCount_eq_card (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    foldedCount p n = ((Icc 1 ((n-1)/2)).filter p).card := by
  unfold foldedCount
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun a _ => a+1)
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩,ha.2⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    simp only [mem_filter,mem_Icc] at hb
    refine ⟨b-1, ?_, by omega⟩
    simp only [mem_filter,mem_range]
    have he : b-1+1=b := by omega
    exact ⟨by omega, by simpa only [he] using hb.2⟩

def support (P : Finset ℕ) (a : ℕ) : Finset ℕ := P.filter (fun p => p ∣ a)

theorem gcd_eq_one_iff_disjoint {n a b : ℕ} (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∣ n) :
    n.gcd (a.gcd b) = 1 ↔ Disjoint (support P a) (support P b) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    simp only [support,mem_filter] at hpa hpb
    obtain ⟨hprime, hpn⟩ := (hP p).mp hpa.1
    have hd := Nat.dvd_gcd hpn (Nat.dvd_gcd hpa.2 hpb.2)
    rw [h] at hd
    exact hprime.ne_one (Nat.dvd_one.mp hd)
  · intro h
    by_contra hn
    obtain ⟨p,hprime,hd⟩ := Nat.exists_prime_and_dvd hn
    rcases Nat.dvd_gcd_iff.mp hd with ⟨hpn,hab⟩
    rcases Nat.dvd_gcd_iff.mp hab with ⟨hpa,hpb⟩
    have hp := (hP p).mpr ⟨hprime,hpn⟩
    have ha : p ∈ support P a := by simp [support,hp,hpa]
    have hb : p ∈ support P b := by simp [support,hp,hpb]
    exact Finset.disjoint_left.mp h ha hb

theorem coprime_iff_empty {n a : ℕ} (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ p ∣ n) :
    n.Coprime a ↔ support P a = ∅ := by
  have he := gcd_eq_one_iff_disjoint (n := n) (a := a) (b := a) P hP
  simpa [Nat.coprime_iff_gcd_eq_one] using he

def P4 : Finset ℕ := {5,7,11,13}

theorem support_mod (a : ℕ) :
    support P4 a = P4.filter (fun p => a%p=0) := by
  ext p
  simp [support,Nat.dvd_iff_mod_eq_zero]

/-- Weight used by the finite periodic count really is support cardinality. -/
theorem weight_eq_support_card (a : ℕ) : weight a = (support P4 a).card := by
  rw [support_mod]
  by_cases a5 : a%5=0 <;> by_cases a7 : a%7=0 <;>
    by_cases a11 : a%11=0 <;> by_cases a13 : a%13=0 <;>
    simp only [weight,P4,Finset.filter_insert,Finset.filter_singleton,a5,a7,a11,a13,
      if_true,if_false] <;> simp_all

theorem poolA_iff_support (a : ℕ) : poolA a ↔ support P4 a = {5,7} := by
  rw [support_mod]
  by_cases a5 : a%5=0 <;> by_cases a7 : a%7=0 <;>
    by_cases a11 : a%11=0 <;> by_cases a13 : a%13=0 <;>
    simp only [poolA,P4,Finset.filter_insert,Finset.filter_singleton,a5,a7,a11,a13,
      if_true,if_false] <;> simp_all <;> decide

theorem poolB_iff_support (a : ℕ) : poolB a ↔ support P4 a = {11,13} := by
  rw [support_mod]
  by_cases a5 : a%5=0 <;> by_cases a7 : a%7=0 <;>
    by_cases a11 : a%11=0 <;> by_cases a13 : a%13=0 <;>
    simp only [poolB,P4,Finset.filter_insert,Finset.filter_singleton,a5,a7,a11,a13,
      if_true,if_false] <;> simp_all <;> decide

theorem nonunit_iff_support (a : ℕ) : nonunit a ↔ 0 < (support P4 a).card := by
  simp only [nonunit,weight_eq_support_card]
theorem multi_iff_support (a : ℕ) : multi a ↔ 2 ≤ (support P4 a).card := by
  simp only [multi,weight_eq_support_card]

/-- Actual Finset cardinalities for the full folded set. -/
theorem exceptional_finset_counts (q : ℕ) :
    let S := Icc 1 ((5005*(2*q+1)-1)/2)
    2*(S.filter (fun a => 0 < (support P4 a).card)).card = 2125*(2*q+1)-1 ∧
    2*(S.filter (fun a => 2 ≤ (support P4 a).card)).card = 397*(2*q+1)-1 ∧
    (S.filter (fun a => support P4 a = {5,7})).card = 60*(2*q+1) ∧
    (S.filter (fun a => support P4 a = {11,13})).card = 12*(2*q+1) := by
  have h := exceptional_counts q
  rw [foldedCount_eq_card, foldedCount_eq_card, foldedCount_eq_card, foldedCount_eq_card] at h
  simpa only [nonunit_iff_support,multi_iff_support,poolA_iff_support,poolB_iff_support] using h

#print axioms foldedCount_eq_card
#print axioms gcd_eq_one_iff_disjoint
#print axioms coprime_iff_empty
#print axioms support_mod
#print axioms weight_eq_support_card
#print axioms nonunit_iff_support
#print axioms multi_iff_support
#print axioms poolA_iff_support
#print axioms poolB_iff_support
#print axioms exceptional_finset_counts

end CompositeSupportBridge
