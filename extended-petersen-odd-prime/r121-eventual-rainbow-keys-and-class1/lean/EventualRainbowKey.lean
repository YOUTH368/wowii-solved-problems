/- SPDX-License-Identifier: MIT -/
import SparseSupportPacking
import SparseFamilyDegrees
import FactorialBudget

namespace EventualRainbowKey
open Finset EPGOrbit TranslationDegrees TranslationPacking
open SparseBlockFamily SparseFamilyBridge UnifiedBlockData
abbrev V (k:ℕ) := ZMod (4*k+1)

/-- Every tag contains a nonempty support. The full slot inventory
therefore bounds the number of tags by the sum of support sizes. -/
theorem tag_count {k B:ℕ} {S:Finset (Fin (2*k))} (F:Family k S univ B) :
    letI := F.ft; letI := F.fi;
    Fintype.card F.T≤2*k := by
  let _ := F.ft
  let _ := F.fi
  calc
    Fintype.card F.T=∑ _t:F.T,(1:ℕ) := by simp
    _ ≤ ∑ t,(F.data.U t).card := sum_le_sum (fun t _=>F.data.size_pos t)
    _ = 2*k := total_support F.data

/-- Complete unconditional eventual equal-support rainbow key theorem,
in the original Fin(2k) label coordinates. The threshold is uniform in
the chosen balanced partition. -/
theorem eventual_label_keys :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→∀ S:Finset (Fin (2*k)),S.card=k→
      Nonempty (ActualMatchingKey.Key k (S.image len)) := by
  obtain ⟨N0,hN0⟩:=SparseSupportPacking.asymptotic_sparse_packing
  let K:=max 9 (max N0 ((FactorialBudget.threshold 256)^2))
  refine ⟨K,?_⟩
  intro k hk S hS
  change max 9 (max N0 ((FactorialBudget.threshold 256)^2))≤4*k+1 at hk
  have hmin : 9≤4*k+1 := (le_max_left _ _).trans hk
  have hk2 : 2≤k := by omega
  have hN : N0≤4*k+1 := ((le_max_left N0 _).trans (le_max_right 9 _)).trans hk
  have hth : (FactorialBudget.threshold 256)^2≤4*k+1 :=
    ((le_max_right N0 _).trans (le_max_right 9 _)).trans hk
  let r:=(4*k+1).sqrt+1
  have hbudget : (4*k+1)*256^r<r.factorial :=
    (FactorialBudget.sqrt_budget 256 (4*k+1) (by decide) hth).2
  obtain ⟨F⟩:=full_family k hk2 S hS r hbudget
  let _ := F.ft
  let _ := F.dt
  let _ := F.fi
  have hn : Fintype.card (V k)=4*k+1:= ZMod.card _
  have hT : Fintype.card F.T≤Fintype.card (V k) := by
    rw [hn]
    exact (tag_count F).trans (by omega)
  have hSum : 2*(∑ t,(F.data.U t).card)≤Fintype.card (V k) := by
    rw [total_support F.data,hn]
    omega
  have hC : ∀ δ:V k,δ≠0→
      (active F.data.U δ).card≤12*((Fintype.card (V k)).sqrt+1)+11 := by
    rw [hn]
    exact F.sparse
  have hN' : N0≤Fintype.card (V k) := by rw [hn]; exact hN
  obtain ⟨f,hf⟩:=hN0 (V k) F.T hN' hT F.data.U F.data.size hSum hC
  obtain ⟨P,hP⟩:=aperfect_of_placements F.data.U f hf
  exact full_key_of_aperfect F.data P hP

/-- The original literal reduced connection set can be reindexed into
Fin labels without changing any direction or its color. -/
theorem literal_label_set {k:ℕ} (R:Finset (V k)) (hR:R⊆positiveLengths (4*k+1))
    (hk:R.card=k) :
    ∃ S:Finset (Fin (2*k)),S.card=k ∧ S.image len=R := by
  let S := (univ :Finset (Fin (2*k))).filter (fun i=>len i∈R)
  have he : S.image len=R := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,rfl⟩:=len_onto z (hR hz)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  refine ⟨S,?_,he⟩
  rw [←card_image_of_injective S len_inj,he,hk]

/-- Unconditional eventual actual Key for any admissible literal first
connection set. This statement is independent of the prime-factor
structure of the modulus. -/
theorem eventual_literal_keys :
    ∃ N:ℕ,∀ k:ℕ,N≤4*k+1→∀ R:Finset (V k),
      R⊆positiveLengths (4*k+1)→R.card=k→Nonempty (ActualMatchingKey.Key k R) := by
  obtain ⟨N,hN⟩:=eventual_label_keys
  refine ⟨N,?_⟩
  intro k h kset hR hk
  obtain ⟨S,hS,rfl⟩:=literal_label_set kset hR hk
  exact hN k h S hS

#print axioms tag_count
#print axioms eventual_label_keys
#print axioms literal_label_set
#print axioms eventual_literal_keys
end EventualRainbowKey
