/- SPDX-License-Identifier: MIT -/
import FoldedHostCounts
namespace HostBarrierBounds
open Finset SimpleGraph PrimeSupportCounts FoldedHost FoldedHostCounts
open BlowupComponents BlowupBounds TutteBarrier UniversalThreshold
noncomputable section

theorem coeff_even {P : Finset ℕ} {m : ℕ} (T : Finset (Finset ℕ))
    (hp : ∀ p∈P,p.Prime) (hT : ∀ A∈T,A⊆P ∧ A.Nonempty)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    Even (coeff P T) := by
  have h := paired_sat_formula T hp hT ho hm
  have he : Even (m*coeff P T) := ⟨(sat T : Set (V P m)).ncard+
    (sat (iso T) : Set (V P m)).ncard+(if P∈T then 1 else 0),by omega⟩
  have hom := (Nat.odd_mul.mp ho).2
  rw [← Nat.not_odd_iff_even]
  intro hc
  exact (Nat.not_odd_iff_even.mpr he) (Nat.odd_mul.mpr ⟨hom,hc⟩)

theorem active_card {P : Finset ℕ} {m : ℕ} {W : Set (V P m)}
    (hW : W⊆nonunits P m) : (active W).card ≤ 2^P.card-1 := by
  have h : active W⊆P.powerset.erase ∅ := by
    intro A ha
    exact mem_erase.mpr ⟨(active_subsets hW A ha).2.ne_empty,
      mem_powerset.mpr (active_subsets hW A ha).1⟩
  exact (Finset.card_le_card h).trans_eq (by rw [card_erase_of_mem (by simp),card_powerset])

theorem barrier_upper_aux {P : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) :
    barrier (graph P m) W ≤
       (sat (active W) : Set (V P m)).ncard+
       (sat (iso (active W)) : Set (V P m)).ncard+
       (nonisoComp (TypeGraph.graph (active W) (active_nonempty hW))).ncard := by
  have h := odd_upper (TypeGraph.graph (active W) (active_nonempty hW)) (active_surj W)
  rw [← active_comap W hW,isoVerts_card W hW] at h
  have h1 := Set.ncard_le_ncard (W_subset_sat W)
  have h2 : (W ∩ sat (iso (active W))).ncard ≤ (sat (iso (active W)) : Set (V P m)).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right
  unfold barrier
  omega

theorem barrier_coarse {P : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) (hp : ∀ p∈P,p.Prime)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) :
    barrier (graph P m) W ≤ m*coeff P (active W)/2+(2^P.card-1) := by
  have hu := barrier_upper_aux W hW
  have hc := noniso_bound (TypeGraph.graph (active W) (active_nonempty hW))
  have hcc : Nat.card (active W : Finset (Finset ℕ))=(active W).card := by
    simp
  rw [hcc] at hc
  have hcard := active_card hW
  have hf := paired_sat_formula (active W) hp (active_subsets hW) ho hm
  omega

theorem top_full {P S : Finset ℕ} (hS : S⊆P) (hs : S.Nonempty) :
    P∈TypeGraph.meet P S := by
  apply TypeGraph.mem_meet.mpr
  refine ⟨fun _ h => h,fun hd => ?_⟩
  obtain ⟨s,hs'⟩ := hs
  exact Finset.disjoint_left.mp hd (hS hs') hs'

theorem barrier_top_upper {P S : Finset ℕ} {m : ℕ} (W : Set (V P m))
    (hW : W⊆nonunits P m) (hp : ∀ p∈P,p.Prime)
    (ho : Odd (prodP P*m)) (hm : 3 ≤ m) (hS : S⊆P) (hs : S.Nonempty)
    (he : active W=TypeGraph.meet P S) :
    barrier (graph P m) W ≤ m*coeff P (active W)/2 := by
  have hu := barrier_upper_aux W hW
  have aux (T : Finset (Finset ℕ)) (hT : ∀ A∈T,A.Nonempty)
      (h : T=TypeGraph.meet P S) : (nonisoComp (TypeGraph.graph T hT)).ncard≤1 := by
    subst T
    exact TypeGraph.noniso_comp_le_one hS
  have hc := aux (active W) (active_nonempty hW) he
  have hf := paired_sat_formula (active W) hp (active_subsets hW) ho hm
  have hfull : P∈active W := he.symm ▸ top_full hS hs
  simp only [if_pos hfull] at hf
  omega

theorem barrier_top_attained {P S : Finset ℕ} {m : ℕ}
    (hp : ∀ p∈P,p.Prime) (ho : Odd (prodP P*m)) (hm : 3 ≤ m)
    (hS : S⊆P) (hs : S.Nonempty) :
    ∃ W : Set (V P m), W⊆nonunits P m ∧ active W=TypeGraph.meet P S ∧
      m*coeff P (active W)/2 ≤ barrier (graph P m) W+1 := by
  let T := TypeGraph.meet P S
  let W : Set (V P m) := sat T
  have hT : ∀ A∈T,A⊆P := fun A ha => (TypeGraph.mem_meet.mp ha).1
  have hW : W⊆nonunits P m := fun x hx => TypeGraph.meet_nonempty _ hx
  have he : active W=T := active_sat T hp hT ho hm
  have hi : sat (iso (active W)) ⊆ W := by
    intro a ha
    change typ a∈iso (active W) at ha
    change typ a∈T
    rw [← he]
    exact (mem_filter.mp ha).1
  have hlo := odd_lower (TypeGraph.graph (active W) (active_nonempty hW)) (activeMap W)
  rw [← active_comap W hW,isoVerts_card W hW,Set.inter_eq_right.mpr hi] at hlo
  have hf := paired_sat_formula (active W) hp (active_subsets hW) ho hm
  have hfull : P∈active W := he.symm ▸ top_full hS hs
  simp only [if_pos hfull] at hf
  refine ⟨W,hW,he,?_⟩
  have hcard : (sat (active W) : Set (V P m)).ncard=W.ncard := by rw [he]
  rw [hcard] at hf
  unfold barrier
  omega

#print axioms coeff_even
#print axioms active_card
#print axioms barrier_upper_aux
#print axioms barrier_coarse
#print axioms top_full
#print axioms barrier_top_upper
#print axioms barrier_top_attained
end
end HostBarrierBounds
