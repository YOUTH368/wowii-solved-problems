/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace GreedyQuartetPacking
open Finset

def shifted (a : ℤ) (Q : Finset ℤ) : Finset ℤ := Q.image (a + ·)

def forbidden (U Q : Finset ℤ) : Finset ℤ := (U ×ˢ Q).image (fun p => p.1 - p.2)

theorem forbidden_card (U Q : Finset ℤ) : (forbidden U Q).card ≤ U.card * Q.card := by
  unfold forbidden
  exact card_image_le.trans (by rw [card_product])

theorem shifted_disjoint (U Q : Finset ℤ) (a : ℤ) (ha : a ∉ forbidden U Q) :
    Disjoint U (shifted a Q) := by
  rw [disjoint_left]
  intro x hxU hxQ
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hxQ
  apply ha
  exact mem_image.mpr ⟨(a+v,v),mem_product.mpr ⟨hxU,hv⟩,by simp⟩

theorem one_shift (U Q : Finset ℤ) (i : ℕ) (b : ℤ)
    (hU : U.card ≤ 4*i) (hQ : Q.card ≤ 4) :
    ∃ a : ℤ, b ≤ a ∧ a ≤ b+16*(i:ℤ) ∧ Disjoint U (shifted a Q) := by
  let I := Icc b (b+16*(i:ℤ))
  have hI : I.card = 16*i+1 := by
    simp [I, Int.card_Icc]
    omega
  have hF : (forbidden U Q).card ≤ 16*i := by
    calc
      _ ≤ U.card * Q.card := forbidden_card U Q
      _ ≤ (4*i)*4 := Nat.mul_le_mul hU hQ
      _ = 16*i := by omega
  have hex : ∃ a∈ I, a ∉ forbidden U Q := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    omega
  obtain ⟨a,ha,hn⟩ := hex
  have hb := mem_Icc.mp ha
  exact ⟨a,hb.1,hb.2,shifted_disjoint U Q a hn⟩

/-- Greedy packing for any sequence of at most four-point sets.
The translation range is linear in the prefix index, no geometry needed. -/
theorem prefix_pack (Q : ℕ → Finset ℤ) (hQ : ∀ i, (Q i).card ≤ 4) (b : ℤ) (m : ℕ) :
    ∃ a : ℕ → ℤ, (∀ i<m, b ≤ a i ∧ a i ≤ b+16*(i:ℤ)) ∧
      ∀ i<m, ∀ j<m, i≠j → Disjoint (shifted (a i) (Q i)) (shifted (a j) (Q j)) := by
  induction m with
  | zero => exact ⟨fun _ => b,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,hd⟩ := ih
    let U := (range m).biUnion (fun i => shifted (a i) (Q i))
    have hU : U.card ≤ 4*m := by
      have hC : ∀ i∈range m, (shifted (a i) (Q i)).card ≤ 4 := by
        intro i _
        exact card_image_le.trans (hQ i)
      calc
        U.card ≤ (range m).card*4 := card_biUnion_le_card_mul _ _ _ hC
        _ = 4*m := by simp [Nat.mul_comm]
    obtain ⟨t,ht₁,ht₂,htd⟩ := one_shift U (Q m) m b hU (hQ m)
    let a' := Function.update a m t
    refine ⟨a',?_,?_⟩
    · intro i hi
      by_cases he : i=m
      · subst i
        simpa [a'] using And.intro ht₁ ht₂
      · have hh := ha i (by omega)
        simpa [a',Function.update_of_ne he] using hh
    · intro i hi j hj hn
      have hsub : ∀ k<m, shifted (a k) (Q k) ⊆ U := by
        intro k hk x hx
        apply mem_biUnion.mpr
        exact ⟨k,mem_range.mpr hk,hx⟩
      by_cases him : i=m
      · subst i
        have hh := htd.symm.mono_right (hsub j (by omega))
        simpa [a',Function.update_of_ne (Ne.symm hn)] using hh
      · by_cases hjm : j=m
        · subst j
          have hh := htd.mono_left (hsub i (by omega))
          simpa [a',Function.update_of_ne hn] using hh
        · have hh := hd i (by omega) j (by omega) hn
          simpa [a',Function.update_of_ne him,Function.update_of_ne hjm] using hh

/-- If local quartet offsets lie in [0,8i+7], all packed points fit in
the open band (K,K+2k), provided the linear packing budget holds. -/
theorem linear_band_pack (Q : ℕ → Finset ℤ) (hQ : ∀ i, (Q i).card ≤ 4)
    (hV : ∀ i, ∀ v∈Q i, 0 ≤ v ∧ v≤8*(i:ℤ)+7)
    (K k : ℤ) (m : ℕ) (hBudget : 24*(m:ℤ)-16 ≤ 2*k-1) :
    ∃ a : ℕ→ℤ, (∀ i<m, K+1≤a i ∧ a i≤K+1+16*(i:ℤ)) ∧
      (∀ i<m, ∀ j<m, i≠j → Disjoint (shifted (a i) (Q i)) (shifted (a j) (Q j))) ∧
      (∀ i<m, ∀ v∈Q i, K < a i+v ∧ a i+v < K+2*k) := by
  obtain ⟨a,ha,hd⟩ := prefix_pack Q hQ (K+1) m
  refine ⟨a,ha,hd,?_⟩
  intro i hi v hv
  have hb := ha i hi
  have hLocal := hV i v hv
  omega

#print axioms forbidden_card
#print axioms shifted_disjoint
#print axioms one_shift
#print axioms prefix_pack
#print axioms linear_band_pack
end GreedyQuartetPacking
