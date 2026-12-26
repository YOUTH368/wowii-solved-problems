/- SPDX-License-Identifier: MIT -/
import OddEPGFinal
set_option warningAsError true
namespace OddEPG
noncomputable section
open Set EPGHole EPGOrbit EPGGraph

/-- The actual connection set: one length from each consecutive odd/even pair.
No reference to the auxiliary permutation of the cycle slots. -/
def prescribedLengths (k : ℕ) (sw : ℤ → Bool) : Finset (ZMod (4*k+1)) :=
  (Finset.Icc (1:ℤ) (k:ℤ)).image (fun i => (leftLength sw i : ZMod (4*k+1)))

theorem sideDiffs_eq_prescribed {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) :
    sideDiffs k order sw false = prescribedLengths k sw := by
  ext d
  unfold sideDiffs prescribedLengths
  rw [Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨i,_,hi⟩
    have hh := ord.mapsTo (slot_mem i)
    exact ⟨order (slot i),Finset.mem_Icc.mpr hh,hi⟩
  · rintro ⟨a,ha,he⟩
    have ha' : a∈Icc 1 (k:ℤ) := Finset.mem_Icc.mp ha
    obtain ⟨j,hj,hja⟩ := ord.surjOn ha'
    obtain ⟨i,hi⟩ := slot_surj hj
    refine ⟨i,Finset.mem_univ _,?_⟩
    change (leftLength sw (order (slot i)) : ZMod (4*k+1))=d
    rw [hi,hja,he]

theorem prescribedLengths_subset (k : ℕ) (sw : ℤ → Bool) :
    prescribedLengths k sw ⊆ positiveLengths (4*k+1) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  exact intLength_mem_pos (left_right_lengths_int sw (Finset.mem_Icc.mp hi)).1

theorem prescribedLengths_card (k : ℕ) (sw : ℤ → Bool) :
    (prescribedLengths k sw).card = k := by
  have ord : BijOn (fun x : ℤ => x) (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)) :=
    ⟨fun _ hx => hx,fun _ _ _ _ h => h,fun x hx => ⟨x,hx,rfl⟩⟩
  rw [←sideDiffs_eq_prescribed sw ord]
  exact sideDiffs_card sw ord false

/-- The ordinary rank of index i in case A (only r is omitted). -/
def aRank (r i : ℤ) : ℤ := if i<r then i else i-1
/-- The ordinary rank of index i in case B (1 and r are omitted). -/
def bRank (r i : ℤ) : ℤ := if i<r then i-1 else i-2

theorem aRank_index (r j : ℤ) : aRank r (aIndex r j)=j := by
  by_cases h : j<r
  · simp [aRank,aIndex,h]
  · have h' : ¬ j+1<r := by omega
    simp [aRank,aIndex,h,h']

theorem bRank_index (r j : ℤ) : bRank r (bIndex r j)=j := by
  by_cases h : j+1<r
  · simp [bRank,bIndex,h]
  · have h' : ¬ j+2<r := by omega
    simp [bRank,bIndex,h,h']

/-- Precisely the wider family in the paper: ordinary index, high enough that
its swapped label lies above all early endpoints, excluding a collision with
the final special middle label. -/
def aAllowed (k r i : ℤ) : Prop :=
  i∈Icc 1 k ∧ i≠r ∧ k+5  ≤  3*i ∧ aRank r i-1+2*i ≠ k+2*r-2
def bAllowed (k r i : ℤ) : Prop :=
  i∈Icc 2 k ∧ i≠r ∧ k+5  ≤  3*i ∧ bRank r i-1+2*i ≠ k+2*r

theorem aAllowed_wide (k r : ℤ) (sw : ℤ → Bool)
    (hS : ∀ i, sw i=true → aAllowed k r i) : WideA k r sw ∧ sw r=false := by
  constructor
  · intro j _ _ hs
    have h := hS (aIndex r j) hs
    unfold aAllowed at h
    rw [aRank_index] at h
    exact h.2.2
  · cases hs : sw r
    · rfl
    · exact False.elim ((hS r hs).2.1 rfl)

theorem bAllowed_wide (k r : ℤ) (sw : ℤ → Bool)
    (hS : ∀ i, sw i=true → bAllowed k r i) : WideB k r sw ∧ sw 1=false ∧ sw r=false := by
  refine ⟨?_,?_,?_⟩
  · intro j _ _ hs
    have h := hS (bIndex r j) hs
    unfold bAllowed at h
    rw [bRank_index] at h
    exact h.2.2
  · cases hs : sw 1
    · rfl
    · have h := (hS 1 hs).1.1
      omega
  · cases hs : sw r
    · rfl
    · exact False.elim ((hS r hs).2.1 rfl)

/-- The actual explicit support of allowed swaps, as a function of odd k.
For k=3 mod 4 the final special index is 3(k+1)/4, otherwise (3k+1)/4. -/
def oddAllowed (k : ℕ) (i : ℤ) : Prop :=
  if k%4=3 then aAllowed k (3*((k:ℤ)+1)/4) i
  else bAllowed k ((3*(k:ℤ)+1)/4) i

variable (k : ℕ) [Fact (4*k+1).Prime]

/-- For every odd k>=3, prime n=4k+1 and every subset of the explicit wider
admissible swap indices, the actual complementary circulant prism has
a one-factorization into 2k+1 perfect matchings. -/
theorem odd_prime_prescribed_factors (sw : ℤ → Bool)
    (hk : 3 ≤ k) (hodd : k%2=1)
    (hS : ∀ i, sw i=true → oddAllowed k i) :
    HasFactors (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using hS i hi
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    rw [←sideDiffs_eq_prescribed sw (aPairIndex_bij hk' hr)]
    exact caseA_actual_factors k r sw hk' hr hW hsp
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using hS i hi
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    rw [←sideDiffs_eq_prescribed sw (bPairIndex_bij hk' hr)]
    exact caseB_actual_factors k r sw hk' hr hW h1' hr'

/-- Explicit non-swapped odd/even connection sets are a direct corollary. -/
theorem odd_prime_odd_lengths_factors (hk : 3 ≤ k) (hodd : k%2=1) :
    HasFactors (extendedPetersen
      ((Finset.Icc (1:ℤ) (k:ℤ)).image (fun i : ℤ => ((2*i-1:ℤ) : ZMod (4*k+1))))) (2*k+1) := by
  have h := odd_prime_prescribed_factors k (fun _ => false) hk hodd (by simp)
  simpa [prescribedLengths,leftLength] using h

#print axioms sideDiffs_eq_prescribed
#print axioms prescribedLengths_subset
#print axioms prescribedLengths_card
#print axioms odd_prime_prescribed_factors
#print axioms odd_prime_odd_lengths_factors
end
end OddEPG
