import CompositeExceptionalSelection
import CompositeExceptionalCap
import CompositeReserveCompletion
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace CompositeExceptionalGrouping
open Finset CompositeFoldedCounts CompositeSupportBridge CompositeExceptionalSelection
  CompositeExceptionalCap CompositeReserveCompletion CompositePairingAssembly

theorem multis_eq (X : Finset ℕ) : multis (support P4) X = X.filter multi := by
  ext a
  simp only [multis,mem_filter,multi_iff_support]

theorem units_eq (X : Finset ℕ) : units (support P4) X = X.filter (fun a => ¬ nonunit a) := by
  ext a
  simp only [units,mem_filter,nonunit_iff_support,not_lt,Nat.le_zero,card_eq_zero]

theorem units_add_nonunit (X : Finset ℕ) :
    (X.filter nonunit).card + (units (support P4) X).card = X.card := by
  rw [units_eq]
  exact card_filter_add_card_filter_not (s:=X) nonunit

theorem repair_numeric (k n m u eps : ℕ)
    (hs : n+u=k) (hn : n < k) (he : eps ≤ 1) :
    eps ≤ u ∧ m-2*((n+m+eps-k+1)/2) ≤ u-eps := by omega

/-- Actual full finite-set grouping in the sole exceptional prime-support case.
Every size-k subset of the folded lengths is matched into support-compatible
pairs and a reserved unit when k is odd, without count or pairing premises. -/
theorem exceptional_grouping (q k : ℕ) (X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1)
    (hX : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2)) (hk : X.card=k)
    (hP : ∀ p, p ∈ P4 ↔ p.Prime ∧ p ∣ (4*k+1)) :
    Grouping (support P4) X (k%2) := by
  let eps := k%2
  have hE : eps ≤ 1 := by dsimp [eps]; omega
  obtain ⟨ha,hb,hN⟩ := demand_bound q k eps X hn hE hX hk
  obtain ⟨A,B,hA,hB,hAc,hBc,hdis,_,e,he⟩ := exceptional_select q k eps X hn hE hX hk hP
  let r := demand X eps
  change A.card=r at hAc
  change B.card=r at hBc
  have hAM : A ⊆ multis (support P4) X := by
    rw [multis_eq]
    intro a ha
    obtain ⟨haX,haP⟩ := mem_filter.mp (hA ha)
    exact mem_filter.mpr ⟨haX,poolA_implies_multi a haP⟩
  have hBM : B ⊆ multis (support P4) X := by
    rw [multis_eq]
    intro a hb
    obtain ⟨haX,haP⟩ := mem_filter.mp (hB hb)
    exact mem_filter.mpr ⟨haX,poolB_implies_multi a haP⟩
  have he' : ∀ a : A, Disjoint (support P4 a.val) (support P4 (e a).val) :=
    fun a => (gcd_eq_one_iff_disjoint P4 hP).mp (he a)
  have hsum := units_add_nonunit X
  rw [hk] at hsum
  obtain ⟨hreserve,hrep⟩ := repair_numeric k (X.filter nonunit).card
    (X.filter multi).card (units (support P4) X).card eps hsum hN hE
  have hrepair : (multis (support P4) X).card-2*r ≤ (units (support P4) X).card-eps := by
    rw [multis_eq]
    dsimp only [r,demand]
    rw [hk]
    exact hrep
  have hp : ∃ t : ℕ, X.card=2*t+eps := by
    refine ⟨k/2,?_⟩
    dsimp [eps]
    omega
  have hc : ∀ p : ℕ, 2*((X.filter (fun a => support P4 a={p})).card +
      (multis (support P4) X).card) ≤ X.card-eps := by
    intro p
    exact exceptional_singleton_cap q k eps X hn hE hk hX p
  exact complete_from_repair (support P4) X A B eps r hAM hBM hdis hAc hBc e he'
    hreserve hrepair hp hc

/-- Direct number-theoretic corollary including all pairs exactly once. -/
theorem exceptional_coprime_grouping (q k : ℕ) (X : Finset ℕ)
    (hn : 5005*(2*q+1)=4*k+1)
    (hX : X ⊆ Icc 1 ((5005*(2*q+1)-1)/2)) (hk : X.card=k)
    (hP : ∀ p, p ∈ P4 ↔ p.Prime ∧ p ∣ (4*k+1)) :
    ∃ R A B : Finset ℕ, R ⊆ X ∧ R.card=k%2 ∧
      (∀ a ∈ R, (4*k+1).Coprime a) ∧ A∪B=X \ R ∧ Disjoint A B ∧
      ∃ e : A ≃ B, ∀ a : A, (4*k+1).gcd (a.val.gcd (e a).val)=1 := by
  obtain ⟨R,hR,hRc,hUnit,A,B,hAB,hdis,e,he⟩ := exceptional_grouping q k X hn hX hk hP
  exact ⟨R,A,B,hR,hRc,fun a ha => (coprime_iff_empty P4 hP).mpr (hUnit a ha),
    hAB,hdis,e,fun a => (gcd_eq_one_iff_disjoint P4 hP).mpr (he a)⟩

#print axioms multis_eq
#print axioms units_eq
#print axioms units_add_nonunit
#print axioms repair_numeric
#print axioms exceptional_grouping
#print axioms exceptional_coprime_grouping

end CompositeExceptionalGrouping
