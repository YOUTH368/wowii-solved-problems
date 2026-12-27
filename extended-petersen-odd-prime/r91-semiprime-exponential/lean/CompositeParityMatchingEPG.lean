/- SPDX-License-Identifier: MIT -/
import CompositeAllPowerExponentialFamily

namespace CompositeParityMatchingEPG
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral CompositeUnitNormalize CompositePairCycles
open CompositeDefaultEvenKey CompositePowerPairBridge CompositeOddPowerEPG CompositePrimeSquareEPG
open MatchedRainbowEPG
open Finset

abbrev V (k : ℕ) := ZMod (4*k+1)

/-- The actual positive odd folded lengths of Z/(4k+1). The other
layer uses their complementary even folded lengths. -/
def oddFoldedLengths (k : ℕ) : Finset (V k) :=
  (positiveLengths (4*k+1)).filter (fun a => a.val%2=1)

/-- A same-parity unit matching from all positive folded nonunits,
with a concrete Hamilton pair decomposition for each matched pair.
This interface has no assumption on the factorization of the modulus. -/
structure ParityMatching (k : ℕ) (P : ℕ → ℕ) : Prop where
  rangeParity : ∀ a∈Finset.Icc 1 (2*k), ¬(4*k+1).Coprime a →
    P a∈Finset.Icc 1 (2*k) ∧ (P a)%2=a%2
  unit : ∀ a∈Finset.Icc 1 (2*k), ¬(4*k+1).Coprime a → (4*k+1).Coprime (P a)
  injective : ∀ a∈Finset.Icc 1 (2*k), ∀ b∈Finset.Icc 1 (2*k),
    ¬(4*k+1).Coprime a → ¬(4*k+1).Coprime b → P a=P b → a=b
  pair : ∀ a∈Finset.Icc 1 (2*k), ¬(4*k+1).Coprime a →
    PairDecomp k (a:V k) (P a:V k)

/-- For an arbitrary odd-key pair index permutation, all positive
folded lengths of the same parity as a slot occur on that same side. -/
theorem order_default_same_parity_onto (k : ℕ) (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (b : Bool) (i : Fin k) (q : ℕ) (hq : q∈Finset.Icc 1 (2*k))
    (hpar : q%2=(slotDiff k order (fun _=>false) b i).val%2) :
    ∃ j, (slotDiff k order (fun _=>false) b j).val=q := by
  have hq' := Finset.mem_Icc.mp hq
  have hcast : (q:V k)∈positiveLengths (4*k+1) := by
    apply (mem_positiveLengths_iff _).mpr
    rw [ZMod.val_natCast_of_lt (by omega)]
    constructor <;> omega
  obtain ⟨c,j,hj⟩ := slotDiff_surj (fun _=>false) ord _ hcast
  have hjv : (slotDiff k order (fun _=>false) c j).val=q := by
    rw [hj,ZMod.val_natCast_of_lt (by omega)]
  have hbpar := order_default_parity k order ord b i
  have hcpar := order_default_parity k order ord c j
  rw [hjv,hpar,hbpar] at hcpar
  have hbc : c=b := by cases b <;> cases c <;> simp_all
  subst c
  exact ⟨j,hjv⟩

/-- The ordered alternating rainbow key can be used for any
parity-preserving matched layer decomposition. -/
theorem matching_order_default_chromaticIndex (k : ℕ) (hk : 0<k) (P : ℕ → ℕ)
    (hm : ParityMatching k P) (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order (fun _=>false) b i)) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  classical
  rw [oddFoldedLengths,←order_default_odd_lengths k order ord]
  refine matched_rainbow_chromaticIndex k hk P (slotDiff k order (fun _=>false))
    ?_ hm.unit hm.injective hm.pair (slotDiff_inj (fun _=>false) ord)
    (slotDiff_mem (fun _=>false) ord) (slotDiff_surj (fun _=>false) ord) f hf hkey
  intro b i hnu
  have ha : (slotDiff k order (fun _=>false) b i).val∈Finset.Icc 1 (2*k) := by
    have hpos := (mem_positiveLengths_iff _).mp (slotDiff_mem (fun _=>false) ord b i)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨hq,hpar⟩ := hm.rangeParity _ ha hnu
  exact order_default_same_parity_onto k order ord b i _ hq hpar

theorem matching_even_default_chromaticIndex (h : ℕ) (hh : 1≤h) (P : ℕ → ℕ)
    (hm : ParityMatching (2*h) P) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths (2*h))) (2*(2*h)+1) := by
  classical
  rw [oddFoldedLengths,←square_default_odd_lengths h hh]
  refine matched_rainbow_chromaticIndex (2*h) (by omega) P (defaultEvenDiff h)
    ?_ hm.unit hm.injective hm.pair (defaultEvenDiff_injective h hh)
    (defaultEvenDiff_positive h hh) (defaultEvenDiff_surj h hh) (defaultEvenLabel h)
    (defaultEvenLabel_injective h hh) (defaultEven_key h hh)
  intro b i hnu
  have ha : (defaultEvenDiff h b i).val∈Finset.Icc 1 (2*(2*h)) := by
    have hpos := (mem_positiveLengths_iff _).mp (defaultEvenDiff_positive h hh b i)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨hq,hpar⟩ := hm.rangeParity _ ha hnu
  exact defaultEven_same_parity_onto h hh b i _ hq hpar

theorem matching_odd_default_chromaticIndex (k : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (P : ℕ → ℕ) (hm : ParityMatching k P) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm3 : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, (fun _ : ℤ => false) i=true → aAllowed k r i := by simp
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r (fun _=>false) hA
    apply matching_order_default_chromaticIndex k (by omega) P hm
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r (fun _=>false)))
      (aZLabel_injective k r (fun _=>false) hk' hr hW)
    intro b i
    have hh := a_key_slot_orbit k r (fun _=>false) hk' hr hW hsp b i
    cases b <;> exact hh
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm1 : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, (fun _ : ℤ => false) i=true → bAllowed k r i := by simp
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r (fun _=>false) hB
    apply matching_order_default_chromaticIndex k (by omega) P hm
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r (fun _=>false)))
      (bZLabel_injective k r (fun _=>false) hk' hr hW)
    intro b i
    have hh := b_key_slot_orbit k r (fun _=>false) hk' hr hW h1' hr' b i
    cases b <;> exact hh

/-- A general exact graph theorem for the default odd/even folded
partition; only the concrete parity matching is needed. -/
theorem matching_default_chromaticIndex (k : ℕ) (hk : 2≤k) (P : ℕ → ℕ)
    (hm : ParityMatching k P) :
    HasChromaticIndex (extendedPetersen (oddFoldedLengths k)) (2*k+1) := by
  by_cases ho : k%2=1
  · exact matching_odd_default_chromaticIndex k (by omega) ho P hm
  · let h := k/2
    have he : k=2*h := by dsimp [h]; omega
    have hh : 1≤h := by dsimp [h]; omega
    rw [he] at hm ⊢
    exact matching_even_default_chromaticIndex h hh P hm

#print axioms order_default_same_parity_onto
#print axioms matching_order_default_chromaticIndex
#print axioms matching_even_default_chromaticIndex
#print axioms matching_odd_default_chromaticIndex
#print axioms matching_default_chromaticIndex
end CompositeParityMatchingEPG
