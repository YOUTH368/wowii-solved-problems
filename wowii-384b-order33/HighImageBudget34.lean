import CapRepeatBudget34

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_high_count_image_budget (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V) :
    let H := highVertices G
    let I := H.image (triangleCount G)
    (countSet G).card=I.card+(if (1:ℕ)∈I then 0 else 1)+
      (if (0:ℕ)∈countSet G then 1 else 0) := by
  classical
  dsimp only
  let H := highVertices G
  let I := H.image (triangleCount G)
  have hD := high_low_cover_of_canonical G hshape
  obtain ⟨w,hw⟩ : (lowTwo G).Nonempty := card_pos.mp (by omega)
  have hHigh : w∉H := by
    intro h
    have h1 := mem_highVertices.mp h
    have h2 := mem_lowTwo.mp hw
    omega
  have h1 := positive_nonhigh_count_one G w (lowTwo_pos_of_canonical G hshape hw) hHigh
  have hOne : 1∈countSet G := by
    change 1∈univ.image (triangleCount G)
    exact mem_image.mpr ⟨w,mem_univ _,h1⟩
  have h0I : 0∉I := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have hp := high_pos_of_canonical G hshape hx
    omega
  have hIH : I⊆countSet G := image_subset_image (subset_univ _)
  have hT : countSet G⊆insert 0 (insert 1 I) := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    by_cases hx : x∈H
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hx))
    · by_cases h0 : triangleCount G x=0
      · exact mem_insert.mpr (Or.inl h0)
      · exact mem_insert_of_mem (mem_insert.mpr
          (Or.inl (positive_nonhigh_count_one G x (by omega) hx)))
  have hCard : (insert 1 I).card=I.card+(if (1:ℕ)∈I then 0 else 1) := by
    by_cases h : (1:ℕ)∈I
    · simp only [insert_eq_of_mem h,if_pos h,Nat.add_zero]
    · simp only [card_insert_of_notMem h,if_neg h]
  have hS : insert 1 I⊆countSet G := insert_subset hOne hIH
  have h0 : (0:ℕ)∉insert 1 I := by simpa only [mem_insert,zero_ne_one,false_or] using h0I
  change (countSet G).card=I.card+(if (1:ℕ)∈I then 0 else 1)+(if (0:ℕ)∈countSet G then 1 else 0)
  by_cases hz : (0:ℕ)∈countSet G
  · have h := subset_antisymm hT (insert_subset hz hS)
    calc
      (countSet G).card=(insert 0 (insert 1 I)).card := congrArg card h
      _ = I.card+(if (1:ℕ)∈I then 0 else 1)+(if (0:ℕ)∈countSet G then 1 else 0) := by
        rw [card_insert_of_notMem h0,hCard,if_pos hz]
  · have h : countSet G=insert 1 I :=
      subset_antisymm (fun _ hi => (mem_insert.mp (hT hi)).resolve_left (fun he => hz (he ▸ hi))) hS
    rw [if_neg hz,Nat.add_zero,←hCard,h]

theorem canonical_high_two_below_count (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V) (ht : (countSet G).card=(highVertices G).card+2) :
    let H := highVertices G
    0∈countSet G ∧ (∀ w∈H, 2≤triangleCount G w) ∧ Set.InjOn (triangleCount G) (H:Set V) := by
  classical
  dsimp only
  let H := highVertices G
  let I := H.image (triangleCount G)
  have h := canonical_high_count_image_budget G hshape hn
  change (countSet G).card=I.card+(if (1:ℕ)∈I then 0 else 1)+(if (0:ℕ)∈countSet G then 1 else 0) at h
  change (countSet G).card=H.card+2 at ht
  have hI : I.card≤H.card := card_image_le
  have h0 : 0∈countSet G := by
    by_contra hz
    rw [if_neg hz] at h
    split at h <;> omega
  have h1 : 1∉I := by
    intro h1
    rw [if_pos h1,if_pos h0] at h
    omega
  have hEq : I.card=H.card := by
    rw [if_neg h1,if_pos h0] at h
    omega
  refine ⟨h0,?_,injOn_of_card_image_eq hEq⟩
  intro w hw
  have hP := high_pos_of_canonical G hshape hw
  have hN : triangleCount G w≠1 := fun he => h1 (mem_image.mpr ⟨w,hw,he⟩)
  omega

theorem canonical_high_one_below_count (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : (highVertices G).card+2≤Fintype.card V) (ht : (countSet G).card=(highVertices G).card+1) :
    let H := highVertices G
    let I := H.image (triangleCount G)
    (0∈countSet G ∧ 1∉I ∧ H.card-I.card=1) ∨ H.card-I.card=0 := by
  classical
  dsimp only
  let H := highVertices G
  let I := H.image (triangleCount G)
  have h := canonical_high_count_image_budget G hshape hn
  change (countSet G).card=I.card+(if (1:ℕ)∈I then 0 else 1)+(if (0:ℕ)∈countSet G then 1 else 0) at h
  change (countSet G).card=H.card+1 at ht
  change (0∈countSet G ∧ 1∉I ∧ H.card-I.card=1) ∨ H.card-I.card=0
  have hI : I.card≤H.card := card_image_le
  by_cases h0 : (0:ℕ)∈countSet G <;> by_cases h1 : (1:ℕ)∈I
  · exact Or.inr (by rw [if_pos h0,if_pos h1] at h; omega)
  · exact Or.inl ⟨h0,h1,by rw [if_pos h0,if_neg h1] at h; omega⟩
  · exfalso
    rw [if_neg h0,if_pos h1] at h
    omega
  · exact Or.inr (by rw [if_neg h0,if_neg h1] at h; omega)

#print axioms canonical_high_two_below_count
#print axioms canonical_high_one_below_count
end Wowii384b.Kernel

