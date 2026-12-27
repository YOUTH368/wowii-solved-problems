import Mathlib
import CompositeHalfPairing
import CompositeMonotonePairing

namespace CompositeResidualArrangement
open Finset

/-- Sorting the lexicographic pairs (label,vertex) produces a genuine
bijection from positions to the supplied residual finite set. -/
theorem exists_sorted_enum {h : ℕ} (S : Finset ℕ) (hS : S.card=2*h)
    (label : ℕ → ℕ) :
    ∃ e : Fin (2*h) ≃ S, Monotone (fun i => label (e i).val) := by
  classical
  let f : ℕ ↪ Lex (ℕ × ℕ) :=
    ⟨fun a => toLex (label a,a), fun a b hab => congrArg (fun z => (ofLex z).2) hab⟩
  let T := S.map f
  have hT : T.card = 2*h := by simp [T,hS]
  let iso := T.orderIsoOfFin hT
  let em := Finset.equivMap f S
  let e := iso.toEquiv.trans em.symm
  refine ⟨e,?_⟩
  intro i j hij
  have he (k : Fin (2*h)) : f (e k).val = (iso k).val := by
    have hk := congrArg Subtype.val (em.apply_symm_apply (iso k))
    exact hk
  have hm := iso.monotone hij
  have hh := Prod.Lex.monotone_fst (iso i).val (iso j).val hm
  rw [← he i, ← he j] at hh
  exact hh

/-- Every label count transports exactly under the genuine bijection. -/
theorem fiber_card_eq {h : ℕ} {S : Finset ℕ}
    (e : Fin (2*h) ≃ S) (label : ℕ → ℕ) (b : ℕ) :
    ((Finset.univ : Finset (Fin (2*h))).filter (fun i => label (e i).val=b)).card =
      (S.filter (fun a => label a=b)).card := by
  classical
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    simp only [mem_filter,mem_univ,true_and] at hi
    exact mem_filter.mpr ⟨(e i).property,hi⟩
  · intro i _ j _ he
    exact e.injective (Subtype.ext he)
  · intro a ha
    obtain ⟨haS,hab⟩ := mem_filter.mp ha
    refine ⟨e.symm ⟨a,haS⟩, ?_, ?_⟩
    · simp [hab]
    · simp

/-- Sorted finite set pairing under the maximum label frequency condition.
The endpoint produces a real bijection, not an assumed sorted array. -/
theorem actual_label_pairing {h : ℕ} (S : Finset ℕ) (hS : S.card=2*h)
    (label : ℕ → ℕ) (hc : ∀ b : ℕ, (S.filter (fun a => label a=b)).card ≤ h) :
    ∃ e : Fin (2*h) ≃ S, ∀ i : Fin h,
      label (e (CompositeMonotonePairing.low i)).val ≠
      label (e (CompositeMonotonePairing.high i)).val := by
  obtain ⟨e,hm⟩ := exists_sorted_enum S hS label
  refine ⟨e, ?_⟩
  apply CompositeMonotonePairing.sorted_labels_separate (fun i => label (e i).val) hm
  intro b
  rw [fiber_card_eq]
  exact hc b

/-- Label singleton supports by an even number, and each unit with a distinct
odd number.  This allows arbitrarily many units in the residual set. -/
def residualLabel (support : ℕ → Finset ℕ) (a : ℕ) :=
  if h : (support a).Nonempty then 2*(support a).min' h else 2*a+1

theorem label_eq_of_common {support : ℕ → Finset ℕ} {a b p : ℕ}
    (ha : (support a).card ≤ 1) (hb : (support b).card ≤ 1)
    (hpa : p ∈ support a) (hpb : p ∈ support b) :
    residualLabel support a = residualLabel support b := by
  have han : (support a).Nonempty := ⟨p,hpa⟩
  have hbn : (support b).Nonempty := ⟨p,hpb⟩
  have hamin : (support a).min' han = p := by
    apply Finset.card_le_one.mp ha
    · exact Finset.min'_mem _ _
    · exact hpa
  have hbmin : (support b).min' hbn = p := by
    apply Finset.card_le_one.mp hb
    · exact Finset.min'_mem _ _
    · exact hpb
  simp only [residualLabel, dif_pos han, dif_pos hbn,hamin,hbmin]

theorem residual_label_count {h : ℕ} {S : Finset ℕ} (hh : 1 ≤ h)
    (support : ℕ → Finset ℕ)
    (hcap : ∀ p, (S.filter (fun a => p ∈ support a)).card ≤ h) (b : ℕ) :
    (S.filter (fun a => residualLabel support a=b)).card ≤ h := by
  classical
  by_cases heven : b % 2 = 0
  · apply le_trans (Finset.card_le_card (t := S.filter (fun a => b/2 ∈ support a)) ?_) (hcap (b/2))
    intro a ha
    obtain ⟨haS,hal⟩ := mem_filter.mp ha
    by_cases haN : (support a).Nonempty
    · simp only [residualLabel,dif_pos haN] at hal
      have hmin : (support a).min' haN = b/2 := by omega
      exact mem_filter.mpr ⟨haS, hmin ▸ Finset.min'_mem _ _⟩
    · simp only [residualLabel,dif_neg haN] at hal
      omega
  · apply le_trans ?_ hh
    apply Finset.card_le_one.mpr
    intro a ha c hc
    obtain ⟨_,hal⟩ := mem_filter.mp ha
    obtain ⟨_,hcl⟩ := mem_filter.mp hc
    by_cases haN : (support a).Nonempty
    · simp only [residualLabel,dif_pos haN] at hal
      omega
    · simp only [residualLabel,dif_neg haN] at hal
      by_cases hcN : (support c).Nonempty
      · simp only [residualLabel,dif_pos hcN] at hcl
        omega
      · simp only [residualLabel,dif_neg hcN] at hcl
        omega

/-- Actual finite-set residual partition into two-element blocks with
disjoint prime supports.  The prime class cap is the remaining premise. -/
theorem actual_residual_pairs {h : ℕ} (S : Finset ℕ) (hS : S.card=2*h)
    (support : ℕ → Finset ℕ) (hone : ∀ a ∈ S, (support a).card ≤ 1)
    (hcap : ∀ p, (S.filter (fun a => p ∈ support a)).card ≤ h) :
    ∃ e : Fin (2*h) ≃ S, ∀ i : Fin h,
      Disjoint (support (e (CompositeHalfPairing.low i)).val)
        (support (e (CompositeHalfPairing.high i)).val) := by
  by_cases hh : 1 ≤ h
  · obtain ⟨e,he⟩ := actual_label_pairing S hS (residualLabel support)
      (residual_label_count hh support hcap)
    refine ⟨e,?_⟩
    intro i
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    exact he i (label_eq_of_common (hone _ (e _).property) (hone _ (e _).property) hpa hpb)
  · obtain ⟨e,_⟩ := exists_sorted_enum S hS id
    exact ⟨e,fun i => by have := i.isLt; omega⟩

#print axioms exists_sorted_enum
#print axioms fiber_card_eq
#print axioms actual_label_pairing
#print axioms label_eq_of_common
#print axioms residual_label_count
#print axioms actual_residual_pairs

end CompositeResidualArrangement
