/- SPDX-License-Identifier: MIT -/
import MixedFamilyLabels

namespace MixedFamilyMatching
open Finset EPGOrbit MixedFamilyIndex MixedFamilyLabels MixedPoolQuality
open MixedEightActualBlock MixedEightPartialSums MixedEightInventory MixedRepairInventory MixedRepairCertificate
open FourDirectionBlock AdjacentPairBlock MixedPairRepair
variable {k : ℕ}

noncomputable def familyMatch (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) : (t : Tag M keep)→Bool→Slot t×Bool→MixedEightActualBlock.V k
| .inl g,b,p => match8 k (groupLabel M σ g.val) (groupChoice M σ χ g.val) 0 b ((roleStartEquiv b).symm p.1,p.2)
| .inr (.inl (g,z)),b,p => repairMatch (groupLabel M σ g.val) (groupChoice M σ χ g.val) (fun _=>0) z b p
| .inr (.inr t),b,p => block4 (signedDirections k
    (2*(tailSorted M σ t 0).val+1) (2*(tailSorted M σ t 1).val+1)
    (length2 (tailSorted M σ t 0) (tailSorted M σ t 1) (fun i=>χ (tailSorted M σ t i)))) 0 b p

/-- Good tags are retained only when their C8 walk has no zero proper interval.
For small pools all groups may be repaired instead, so this is vacuous. -/
def ValidKeep (M : Finset (Fin k)) (σ : Equiv.Perm M) (χ : Fin k→Bool) (keep : Fin (M.card/4)→Bool) : Prop :=
  ∀ g,keep g=true→validGroup M σ χ g

theorem familyMatch_inj (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hkeep : ValidKeep M σ χ keep) (t : Tag M keep) (b : Bool) :
    Function.Injective (familyMatch M σ keep χ t b) := by
  rcases t with g|⟨g,z⟩|t
  · exact (match8_inj k _ _ 0 (hkeep g.val g.property) b).comp
      ((Equiv.prodCongr (roleStartEquiv b).symm (Equiv.refl Bool)).injective)
  · exact (repaired_matchings (groupLabel M σ g.val) (groupLabel_inj M σ g.val)
      (groupChoice M σ χ g.val) (fun _=>0) z).1 b
  · exact (repair_two k _ _ (tailSorted_order M σ t) (fun i=>χ (tailSorted M σ t i)) 0).1 b

theorem familyMatch_good_range (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (g : Good M keep) (b : Bool) :
    Set.range (familyMatch M σ keep χ (.inl g) b)=
      Set.range (vertex (groupChoice M σ χ g.val) (base k (groupLabel M σ g.val))) := by
  have h : Set.range (familyMatch M σ keep χ (.inl g) b)=
      Set.range (match8 k (groupLabel M σ g.val) (groupChoice M σ χ g.val) 0 b) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨((roleStartEquiv b).symm p.1,p.2),rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨((roleStartEquiv b) p.1,p.2),by simp [familyMatch]⟩
  rw [h,match8_range]
  simp

theorem familyMatch_range (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (t : Tag M keep) :
    Set.range (familyMatch M σ keep χ t false)=Set.range (familyMatch M σ keep χ t true) := by
  rcases t with g|⟨g,z⟩|t
  · rw [familyMatch_good_range,familyMatch_good_range]
  · exact (repaired_matchings (groupLabel M σ g.val) (groupLabel_inj M σ g.val)
      (groupChoice M σ χ g.val) (fun _=>0) z).2.1
  · exact (repair_two k _ _ (tailSorted_order M σ t) (fun i=>χ (tailSorted M σ t i)) 0).2.1

theorem familyMatch_edge (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (t : Tag M keep) (b : Bool) (i : Slot t) :
    s(familyMatch M σ keep χ t b (i,false),familyMatch M σ keep χ t b (i,true))∈
      edgeOrbit (((familyLabel M σ keep χ b ⟨t,i⟩).val+1:ℕ):MixedEightActualBlock.V k) := by
  rcases t with g|⟨g,z⟩|t
  · change Fin 4 at i
    rw [good_label M σ keep χ g b i,labelAt_val]
    exact match8_edge k _ _ 0 b ((roleStartEquiv b).symm i)
  · change Fin 2 at i
    rw [repair_label M σ keep χ g z b i]
    exact (repaired_matchings (groupLabel M σ g.val) (groupLabel_inj M σ g.val)
      (groupChoice M σ χ g.val) (fun _=>0) z).2.2 b i
  · change Fin 2 at i
    rw [tail_label M σ keep χ t b i]
    exact (repair_two k _ _ (tailSorted_order M σ t) (fun i=>χ (tailSorted M σ t i)) 0).2.2 b i

noncomputable def support (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (t : Tag M keep) : Finset (MixedEightActualBlock.V k) :=
  univ.image (familyMatch M σ keep χ t false)

theorem support_card (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hkeep : ValidKeep M σ χ keep) (t : Tag M keep) :
    (support M σ keep χ t).card=2*Fintype.card (Slot t) := by
  unfold support
  rw [card_image_of_injective _ (familyMatch_inj M σ keep χ hkeep t false),card_univ,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

theorem support_nonempty (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (hkeep : ValidKeep M σ χ keep) (t : Tag M keep) :
    (support M σ keep χ t).Nonempty := by
  apply card_pos.mp
  rw [support_card M σ keep χ hkeep t]
  cases t
  · change 0<2*Fintype.card (Fin 4); decide
  · change 0<2*Fintype.card (Fin 2); decide

theorem support_good (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (g : Good M keep) :
    support M σ keep χ (.inl g)=univ.image
      (vertex (groupChoice M σ χ g.val) (base k (groupLabel M σ g.val))) := by
  ext z
  have h := Set.ext_iff.mp (familyMatch_good_range M σ keep χ g false) z
  simpa [support,Set.mem_range] using h

theorem support_range (M : Finset (Fin k)) (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool)
    (χ : Fin k→Bool) (t : Tag M keep) (b : Bool) :
    (support M σ keep χ t : Set (MixedEightActualBlock.V k))=Set.range (familyMatch M σ keep χ t b) := by
  cases b
  · ext z; simp [support,Set.mem_range]
  · rw [←familyMatch_range]
    ext z; simp [support,Set.mem_range]

/-- The actual mixed-pool tag family uses exactly the original mixed labels
in the indicated colors and has equal-support matching pieces. This is before
any simultaneous translation packing. -/
theorem local_family (P : Finset (Fin k)) (S : Finset (Fin (2*k))) (M : Finset (Fin k))
    (hm : M=ActivePairPools.bucket P (AdjPairPartition.colorOf S) 1)
    (σ : Equiv.Perm M) (keep : Fin (M.card/4)→Bool) (hEven : Even M.card)
    (hkeep : ValidKeep M σ (fun i=>AdjPairPartition.colorOf S i false) keep) :
    let χ := fun i=>AdjPairPartition.colorOf S i false
    Function.Injective (fun p : Bool×(Σ t : Tag M keep,Slot t)=>familyLabel M σ keep χ p.1 p.2) ∧
    (∀ x,x∈ActivePairPools.poolDir M ↔ ∃ b p,familyLabel M σ keep χ b p=x) ∧
    (∀ b p,familyLabel M σ keep χ b p∈S ↔ b=false) ∧
    Fintype.card (Σ t : Tag M keep,Slot t)=M.card ∧
    (∀ t b,Function.Injective (familyMatch M σ keep χ t b)) ∧
    (∀ t,Set.range (familyMatch M σ keep χ t false)=Set.range (familyMatch M σ keep χ t true)) ∧
    (∀ t b i,s(familyMatch M σ keep χ t b (i,false),familyMatch M σ keep χ t b (i,true))∈
      edgeOrbit (((familyLabel M σ keep χ b ⟨t,i⟩).val+1:ℕ):MixedEightActualBlock.V k)) := by
  dsimp only
  let χ := fun i : Fin k=>AdjPairPartition.colorOf S i false
  exact ⟨familyLabel_inj M σ keep χ,familyLabel_range M σ keep χ hEven,
    familyLabel_color P S M hm σ keep hEven,familySlot_card M σ keep hEven,
    familyMatch_inj M σ keep χ hkeep,familyMatch_range M σ keep χ,familyMatch_edge M σ keep χ⟩

#print axioms familyMatch_inj
#print axioms familyMatch_good_range
#print axioms familyMatch_range
#print axioms familyMatch_edge
#print axioms support_card
#print axioms support_nonempty
#print axioms support_good
#print axioms support_range
#print axioms local_family
end MixedFamilyMatching
