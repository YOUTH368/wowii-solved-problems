import CapRescueFamily34
import CapBlockers34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unsafe marks are adjacent selected centers with at least one missing
link to another neighbor of that center. -/
noncomputable def unsafeMarked (G : SimpleGraph V) (C : Finset V) (w : V) : Finset V :=
  ((cutNbrs G w)∩C).filter (fun c => (capBlockers G c w).Nonempty)

noncomputable def usableNeighbors (G : SimpleGraph V) (C : Finset V) (w : V) : Finset V :=
  cutNbrs G w\unsafeMarked G C w

noncomputable def fixedNeighbors (G : SimpleGraph V) (P C : Finset V) (w : V) : Finset V :=
  usableNeighbors G C w\P

noncomputable def rescueFamilyWeight (p k d s f : ℕ) : ℕ :=
  if s=0 then nominalNumerator p d k+conditionalCapBonus p d f k
  else if s=1 then oneFixedNumerator p d k+conditionalCapSecondBonus p d f k
  else availableSlotWeight p d k s

theorem unsafeMarked_subset (G : SimpleGraph V) (C : Finset V) (w : V) :
    unsafeMarked G C w⊆cutNbrs G w :=
  (filter_subset _ _).trans inter_subset_left

theorem usableNeighbors_card (G : SimpleGraph V) (C : Finset V) (w : V) :
    (usableNeighbors G C w).card=(cutNbrs G w).card-(unsafeMarked G C w).card :=
  card_sdiff_of_subset (unsafeMarked_subset G C w)

theorem usableNeighbors_link (G : SimpleGraph V) (C : Finset V) (w c : V)
    (hc : c∈C) (hD : c∈usableNeighbors G C w) :
    cutNbrs G c⊆insert w (cutNbrs G w) := by
  classical
  obtain ⟨hN,hSafe⟩ := mem_sdiff.mp hD
  have hF : capBlockers G c w=∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro h
    exact hSafe (mem_filter.mpr ⟨mem_inter.mpr ⟨hN,hc⟩,h⟩)
  simpa only [hF,empty_union] using capBlockers_link G c w

theorem fixedNeighbors_baseline (G : SimpleGraph V) (P C L : Finset V) (w : V) (d k : ℕ)
    (hw : w∈P) (hPC : Disjoint P C)
    (hd : 1≤d ∧ d≤P.card-1 ∧ d≤(usableNeighbors G C w).card) :
    availableSlotWeight P.card d k (fixedNeighbors G P C w).card≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit (cutNbrs G) L C K)).card := by
  exact available_slot_marginal P C L (fixedNeighbors G P C w) (cutNbrs G) (usableNeighbors G C)
    w k d hw hPC (fun _=>sdiff_subset) (usableNeighbors_link G C)
    (fun h=>G.irrefl (mem_cutNbrs.mp (mem_sdiff.mp h).1)) hd sdiff_subset
    (Finset.disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 h'))

/-- End-to-end local rule for a single unsafe adjacent center. Unlike the
order-35 specialization, the blocker family can have any size. All
eligible outside-pool neighbors are real and remain available. -/
theorem fixedNeighbors_rescue (G : SimpleGraph V) (P C L : Finset V) (w c : V) (d k : ℕ)
    (hw : w∈P) (hPC : Disjoint P C) (hN : cutNbrs G c⊆P)
    (hBad : unsafeMarked G C w={c})
    (hd : 1≤d ∧ d≤P.card-1 ∧ d≤(usableNeighbors G C w).card) :
    rescueFamilyWeight P.card k d (fixedNeighbors G P C w).card (capBlockers G c w).card≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit (cutNbrs G) L C K)).card := by
  classical
  let U := fixedNeighbors G P C w
  let F := capBlockers G c w
  change rescueFamilyWeight P.card k d U.card F.card≤_
  have hcB : c∈unsafeMarked G C w := hBad.symm ▸ mem_singleton_self _
  have hcI := mem_inter.mp (mem_filter.mp hcB).1
  have hd' : d≤((cutNbrs G w).erase c).card := by
    simpa only [usableNeighbors,hBad,sdiff_singleton_eq_erase] using hd.2.2
  have hC : cutNbrs G w⊆P∪insert c U := by
    intro a ha
    by_cases hp : a∈P
    · exact mem_union_left _ hp
    · apply mem_union_right
      by_cases he : a=c
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,by simp [hBad,he]⟩,hp⟩)
  have hSafe : ∀ a∈U, ∀ K⊆P, w∈K →
      (cutNbrs G w\(K∪C)).card≤1 → capSafe (cutNbrs G) C (K∪C) a := by
    intro a ha K hKP hwK hs
    by_cases haC : a∈C
    · exact capSafe_of_link _ _ _ _ a (mem_union_left _ hwK) haC
        (usableNeighbors_link G C w a haC (mem_sdiff.mp ha).1) hs
    · exact Or.inl (fun hh => (mem_union.mp hh).elim (fun h => (mem_sdiff.mp ha).2 (hKP h)) haC)
  by_cases h2 : 2≤U.card
  · have h0 : U.card≠0 := by omega
    have h1 : U.card≠1 := by omega
    rw [rescueFamilyWeight,if_neg h0,if_neg h1]
    exact fixedNeighbors_baseline G P C L w d k hw hPC hd
  · have hRes := conditional_cap_blocker_family P C L U F (cutNbrs G) w c k d hw hcI.2 hPC
        hcI.1 (capBlockers_link G c w) (fun _ h=>hN (mem_erase.mp (mem_sdiff.mp h).1).2)
        (fun h=>(mem_erase.mp (mem_sdiff.mp h).1).1 rfl)
        (Finset.disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h).2 h'))
        (fun h=>G.irrefl (mem_cutNbrs.mp h)) hC
        (fun _ h=>(mem_sdiff.mp (mem_sdiff.mp h).1).1)
        (fun h=>(mem_sdiff.mp (mem_sdiff.mp h).1).2 hcB) hSafe hd' hd.1
    by_cases h0 : U.card=0
    · rw [rescueFamilyWeight,if_pos h0]
      rwa [if_pos h0] at hRes
    · have h1 : U.card=1 := by omega
      rw [rescueFamilyWeight,if_neg h0,if_pos h1]
      rwa [if_neg h0,if_pos h1] at hRes

#print axioms fixedNeighbors_rescue
end Wowii384b.Kernel

