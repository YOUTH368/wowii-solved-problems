/- SPDX-License-Identifier: MIT -/
import GreedyQuartetScalar

namespace LowBlockPacking
open Set OddEPG MultiQuartetCore MultiQuartetMulticycle IntegerSlotTransfer
open SmallQuartet (qPos qPos_inj qPos_onto)
open QuartetMulticycle (qPos_endpoint_inj qPos_endpoint)

def dLenBlocks (h m : ℤ) (L : ℤ → Fin 4 → ℤ) (b : Bool) (j : ℤ) : ℤ :=
  if j < 2*h-2*m then coreLength h m b j
  else L (block h m j) (qPos b (qIndex h m j))

def Band (h m : ℤ) (B : ℤ → Fin 4 → ℤ) (t : ℤ → ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < m → ∀ a:Fin 4,
    2*h-2*m < t i+B i a ∧ t i+B i a < 6*h-2*m

def Separated (m : ℤ) (B : ℤ → Fin 4 → ℤ) (t : ℤ → ℤ) : Prop :=
  ∀ i j, 0 ≤ i → i < m → 0 ≤ j → j < m → i ≠ j → ∀ a b:Fin 4,
    t i+B i a ≠ t j+B j b

def vSlotShift (h m : ℤ) (B : ℤ → Fin 4 → ℤ) (tshift : ℤ → ℤ) (j : ℤ) (t : Bool) : ℤ :=
  if j < 2*h-2*m then if t then coreMiddle h m j else j
  else tshift (block h m j)+B (block h m j)
    (qPos false (qIndex h m j)+(if t then 1 else 0))

theorem vSlotShift_bounds (h m j : ℤ) (B : ℤ → Fin 4 → ℤ) (tshift : ℤ → ℤ) (t : Bool) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hband : Band h m B tshift) (hj : 0 ≤ j) (hk : j < 2*h) :
    0 ≤ vSlotShift h m B tshift j t ∧ vSlotShift h m B tshift j t < 8*h+1 := by
  unfold vSlotShift
  by_cases ht : j < 2*h-2*m
  · rw [if_pos ht]
    cases t
    · simp; omega
    · simp only [if_true]
      by_cases ht':j+1 < 2*h-2*m
      · have := coreMiddle_regular_bounds h m j hm hj ht'
        omega
      · simp [coreMiddle,ht']; omega
  · rw [if_neg ht]
    obtain ⟨hi,him⟩:=block_bounds h m j (by omega) hk
    have := hband (block h m j) hi him (qPos false (qIndex h m j)+(if t then 1 else 0))
    omega

theorem vSlotShift_inj (h m i j : ℤ) (B : ℤ → Fin 4 → ℤ) (tshift : ℤ → ℤ) (b d : Bool) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hband : Band h m B tshift) (hsep : Separated m B tshift)
    (hB : ∀ z, 0 ≤ z → z < m → Function.Injective (B z)) (hi : 0 ≤ i) (hik : i < 2*h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (he : vSlotShift h m B tshift i b=vSlotShift h m B tshift j d) : i=j ∧ b=d := by
  by_cases h1 : i < 2*h-2*m <;> by_cases h2 : j < 2*h-2*m
  · simp only [vSlotShift,if_pos h1,if_pos h2] at he
    cases b <;> cases d
    · simp at he ⊢; exact he
    · simp at he
      have := coreMiddle_low h m j hm hh hj h2
      omega
    · simp at he
      have := coreMiddle_low h m i hm hh hi h1
      omega
    · simp only [if_true] at he
      have hij : i=j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact coreMiddle_inj h m i j hm hh hi hlt h2 he
        · exact coreMiddle_inj h m j i hm hh hj hgt h1 he.symm
      exact ⟨hij,rfl⟩
  · simp only [vSlotShift,if_pos h1,if_neg h2] at he
    have hh':=core_extreme h m i hm hi h1 b
    obtain ⟨hj',hjm⟩:=block_bounds h m j (by omega) hjk
    have := hband (block h m j) hj' hjm (qPos false (qIndex h m j)+(if d then 1 else 0))
    omega
  · simp only [vSlotShift,if_neg h1,if_pos h2] at he
    have hh':=core_extreme h m j hm hj h2 d
    obtain ⟨hi',him⟩:=block_bounds h m i (by omega) hik
    have := hband (block h m i) hi' him (qPos false (qIndex h m i)+(if b then 1 else 0))
    omega
  · simp only [vSlotShift,if_neg h1,if_neg h2] at he
    obtain ⟨hi',him⟩:=block_bounds h m i (by omega) hik
    obtain ⟨hj',hjm⟩:=block_bounds h m j (by omega) hjk
    have hbe : block h m i=block h m j := by
      by_contra hne
      exact hsep (block h m i) (block h m j) hi' him hj' hjm hne _ _ he
    rw [hbe] at he
    have heq : B (block h m j) (qPos false (qIndex h m i)+(if b then 1 else 0)) =
      B (block h m j) (qPos false (qIndex h m j)+(if d then 1 else 0)) := by omega
    obtain ⟨hiq,hbd⟩:=qPos_endpoint_inj (qIndex h m i) (qIndex h m j) b d
      (hB (block h m j) hj' hjm heq)
    exact ⟨by have hI:=index_reconstruct h m i; have hJ:=index_reconstruct h m j; rw [hbe,hiq] at hI; omega,hbd⟩

theorem qCyclicShift (h m z : ℤ) (tshift : ℤ → ℤ) (B L : ℤ → Fin 4 → ℤ) (i : Fin 4)
    (hh : 3*m+1 ≤ h) (hz : 0 ≤ z) (hzm : z < m)
    (hL : ∀ j, 0 ≤ j → j < m → ∀ i, 2 ≤ L j i ∧ L j i ≤ 4*m+1)
    (habs : ∀ j, 0 ≤ j → j < m → ∀ i, |B j (i+1)-B j i|=L j i) :
    cyclicDist (2*h) (tshift z+B z i) (tshift z+B z (i+1))=L z i := by
  unfold cyclicDist
  rw [show tshift z+B z (i+1)-(tshift z+B z i)=B z (i+1)-B z i by ring]
  rw [habs z hz hzm i]
  have := hL z hz hzm i
  rw [min_eq_left (by omega)]

theorem vLeftShift (h m j : ℤ) (B L : ℤ → Fin 4 → ℤ) (tshift : ℤ → ℤ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (hL : ∀ z, 0 ≤ z → z < m → ∀ i, 2 ≤ L z i ∧ L z i ≤ 4*m+1)
    (habs : ∀ z, 0 ≤ z → z < m → ∀ i, |B z (i+1)-B z i|=L z i) :
    cyclicDist (2*h) (vSlotShift h m B tshift j false) (vSlotShift h m B tshift j true)=dLenBlocks h m L false j := by
  by_cases ht : j < 2*h-2*m
  · simp only [vSlotShift,dLenBlocks,if_pos ht,Bool.false_eq_true,if_false,if_true]
    exact coreLeft h m j hm hh hj ht
  · simp only [vSlotShift,dLenBlocks,if_neg ht,Bool.false_eq_true,if_false,if_true,add_zero]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclicShift h m _ tshift B L _ hh hz hzm hL habs

theorem vRightShift (h m j : ℤ) (B L : ℤ → Fin 4 → ℤ) (tshift : ℤ → ℤ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (hL : ∀ z, 0 ≤ z → z < m → ∀ i, 2 ≤ L z i ∧ L z i ≤ 4*m+1)
    (habs : ∀ z, 0 ≤ z → z < m → ∀ i, |B z (i+1)-B z i|=L z i) :
    cyclicDist (2*h) (vSlotShift h m B tshift j true) (vSlotShift h m B tshift (next h m j) false)=dLenBlocks h m L true j := by
  by_cases ht : j < 2*h-2*m
  · have hN : next h m j=coreNext h m j := by simp [next,ht]
    have hNlt : coreNext h m j < 2*h-2*m := hN ▸ (next_main h m j hm hh hj ht).2
    simp only [vSlotShift,dLenBlocks,if_pos ht,if_true,Bool.false_eq_true,if_false,hN,if_pos hNlt]
    exact coreRight h m j hm hh hj ht
  · obtain ⟨hn,_,hb⟩:=next_block h m j (by omega) hjk
    simp only [vSlotShift,dLenBlocks,if_neg ht,if_neg (show ¬next h m j < 2*h-2*m by omega),if_true,Bool.false_eq_true,if_false,add_zero,hb]
    rw [qPos_endpoint,qPos_next h m j hm hh (by omega) hjk]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclicShift h m _ tshift B L _ hh hz hzm hL habs


def LenBounds (m : ℤ) (L : ℤ → Fin 4 → ℤ) : Prop :=
  ∀ z, 0 ≤ z → z < m → ∀ i, 2 ≤ L z i ∧ L z i ≤ 4*m+1

def LenInj (m : ℤ) (L : ℤ → Fin 4 → ℤ) : Prop :=
  ∀ i j, 0 ≤ i → i < m → 0 ≤ j → j < m → ∀ a b : Fin 4, L i a=L j b → i=j ∧ a=b

def LenOnto (m : ℤ) (L : ℤ → Fin 4 → ℤ) : Prop :=
  ∀ a, 2 ≤ a → a ≤ 4*m+1 → ∃ i p, 0 ≤ i ∧ i < m ∧ L i p=a

theorem dLenBlocks_bounds (h m j : ℤ) (L : ℤ → Fin 4 → ℤ) (b : Bool)
    (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hj : 0 ≤ j) (hk : j < 2*h)
    (hL : LenBounds m L) : dLenBlocks h m L b j ∈ Icc 1 (4*h) := by
  unfold dLenBlocks
  by_cases ht : j < 2*h-2*m
  · rw [if_pos ht]
    exact (coreLength_bounds h m j hm hh hj ht b).1
  · rw [if_neg ht,mem_Icc]
    obtain ⟨hi,him⟩:=block_bounds h m j (by omega) hk
    have := hL (block h m j) hi him (qPos b (qIndex h m j))
    omega

theorem dLenBlocks_inj (h m i j : ℤ) (L : ℤ → Fin 4 → ℤ) (b d : Bool)
    (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hi : 0 ≤ i) (hik : i < 2*h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (hL : LenBounds m L) (hI : LenInj m L)
    (he : dLenBlocks h m L b i=dLenBlocks h m L d j) : b=d ∧ i=j := by
  by_cases h1 : i < 2*h-2*m <;> by_cases h2 : j < 2*h-2*m
  · simp only [dLenBlocks,if_pos h1,if_pos h2] at he
    exact coreLength_inj h m i j hm hh hi h1 hj h2 b d he
  · simp only [dLenBlocks,if_pos h1,if_neg h2] at he
    have hB:=(coreLength_bounds h m i hm hh hi h1 b).2
    obtain ⟨hj',hjm⟩:=block_bounds h m j (by omega) hjk
    have := hL (block h m j) hj' hjm (qPos d (qIndex h m j))
    rw [mem_Icc] at hB
    omega
  · simp only [dLenBlocks,if_neg h1,if_pos h2] at he
    have hB:=(coreLength_bounds h m j hm hh hj h2 d).2
    obtain ⟨hi',him⟩:=block_bounds h m i (by omega) hik
    have := hL (block h m i) hi' him (qPos b (qIndex h m i))
    rw [mem_Icc] at hB
    omega
  · simp only [dLenBlocks,if_neg h1,if_neg h2] at he
    obtain ⟨hi',him⟩:=block_bounds h m i (by omega) hik
    obtain ⟨hj',hjm⟩:=block_bounds h m j (by omega) hjk
    obtain ⟨hbe,hpos⟩:=hI _ _ hi' him hj' hjm _ _ he
    obtain ⟨hb,hidx⟩:=qPos_inj b d (qIndex h m i) (qIndex h m j) hpos
    exact ⟨hb,by have hI:=index_reconstruct h m i; have hJ:=index_reconstruct h m j; rw [hbe,hidx] at hI; omega⟩

theorem dLenBlocks_block (h m z : ℤ) (L : ℤ → Fin 4 → ℤ) (b : Bool) (i : Fin 2)
    (hz : 0 ≤ z) (_hzm : z < m) :
    dLenBlocks h m L b (2*h-2*m+2*z+i.val)=L z (qPos b i) := by
  have hB:=block_index h m z i
  unfold dLenBlocks
  rw [if_neg (by have := i.isLt; omega),hB.1,hB.2]

theorem dLenBlocks_surj (h m a : ℤ) (L : ℤ → Fin 4 → ℤ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (ha : a∈Icc 1 (4*h)) (hO : LenOnto m L) :
    ∃ b j, 0 ≤ j ∧ j < 2*h ∧ dLenBlocks h m L b j=a := by
  by_cases hq : a∈Icc 2 (4*m+1)
  · obtain ⟨z,p,hz,hzm,hp⟩:=hO a hq.1 hq.2
    obtain ⟨b,i,hi⟩:=qPos_onto p
    let j:=2*h-2*m+2*z+(i.val:ℤ)
    have hj : 2*h-2*m ≤ j ∧ j < 2*h := by dsimp [j]; have := i.isLt; omega
    exact ⟨b,j,by omega,hj.2,by dsimp [j]; rw [dLenBlocks_block h m z L b i hz hzm,hi,hp]⟩
  · obtain ⟨b,j,hj,hjk,he⟩:=coreLength_surj h m a hm hh ha hq
    exact ⟨b,j,hj,by omega,by simp [dLenBlocks,hjk,he]⟩

theorem dLenBlocks_low_iff (h m a : ℤ) (L : ℤ → Fin 4 → ℤ) (b : Bool) (hm : 1 ≤ m)
    (hh : 3*m+1 ≤ h) (ha : 2 ≤ a) (ha' : a ≤ 4*m+1) :
    (∃ j, 0 ≤ j ∧ j < 2*h ∧ dLenBlocks h m L b j=a) ↔
      ∃ z i, 0 ≤ z ∧ z < m ∧ L z (qPos b i)=a := by
  constructor
  · rintro ⟨j,hj,hjk,he⟩
    by_cases ht : j < 2*h-2*m
    · have hB:=(coreLength_bounds h m j hm hh hj ht b).2
      rw [dLenBlocks,if_pos ht] at he
      rw [mem_Icc] at hB
      omega
    · rw [dLenBlocks,if_neg ht] at he
      obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
      exact ⟨_,_,hz,hzm,he⟩
  · rintro ⟨z,i,hz,hzm,he⟩
    let j:=2*h-2*m+2*z+(i.val:ℤ)
    have hj : 2*h-2*m ≤ j ∧ j < 2*h := by dsimp [j]; have := i.isLt; omega
    exact ⟨j,by omega,hj.2,by dsimp [j]; rw [dLenBlocks_block h m z L b i hz hzm,he]⟩

theorem packing_exists (h m : ℕ) (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (B : ℤ → Fin 4 → ℤ) (hV : ∀ i, 0 ≤ i → i < (m:ℤ) → ∀ a, 0 ≤ B i a ∧ B i a ≤ 8*(m:ℤ)-1) :
    ∃ t : ℤ → ℤ, Band h m B t ∧ Separated m B t := by
  classical
  let Q : ℕ → Finset ℤ := fun i => Finset.univ.image (B i)
  have hQ : ∀ i, (Q i).card ≤ 4 := by
    intro i
    calc
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  obtain ⟨t,ht,hd⟩:=GreedyQuartetPacking.prefix_pack Q hQ (2*(h:ℤ)-2*(m:ℤ)+1) m
  refine ⟨fun z => t z.toNat,?_,?_⟩
  · intro i hi him a
    have hv:=hV i hi him a
    have ht':=ht i.toNat (by omega)
    dsimp
    omega
  · intro i j hi him hj hjm hne a b he
    have hi' : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
    have hj' : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
    have hva : B i a∈Q i.toNat := by
      apply Finset.mem_image.mpr
      exact ⟨a,Finset.mem_univ _,by rw [hi']⟩
    have hvb : B j b∈Q j.toNat := by
      apply Finset.mem_image.mpr
      exact ⟨b,Finset.mem_univ _,by rw [hj']⟩
    have hA : t i.toNat+B i a ∈ GreedyQuartetPacking.shifted (t i.toNat) (Q i.toNat) :=
      Finset.mem_image.mpr ⟨_,hva,rfl⟩
    have hB : t j.toNat+B j b ∈ GreedyQuartetPacking.shifted (t j.toNat) (Q j.toNat) :=
      Finset.mem_image.mpr ⟨_,hvb,rfl⟩
    exact (Finset.disjoint_left.mp (hd i.toNat (by omega) j.toNat (by omega) (by omega))) hA (he.symm ▸ hB)

theorem certificate (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1)
    (B L : ℤ → Fin 4 → ℤ)
    (hV : ∀ i, 0 ≤ i → i < (m:ℤ) → ∀ a, 0 ≤ B i a ∧ B i a ≤ 8*(m:ℤ)-1)
    (hB : ∀ z, 0 ≤ z → z < (m:ℤ) → Function.Injective (B z))
    (hL : LenBounds m L) (hI : LenInj m L) (hO : LenOnto m L)
    (habs : ∀ z, 0 ≤ z → z < (m:ℤ) → ∀ i, |B z (i+1)-B z i|=L z i) :
    ∃ t : ℤ → ℤ, SlotCertificate (2*h) (next h m) (vSlotShift h m B t) (dLenBlocks h m L) := by
  obtain ⟨t,hband,hsep⟩:=packing_exists h m hp B hV
  have hm' : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  have hh' : 3*(m:ℤ)+1 ≤ (h:ℤ) := by exact_mod_cast hh
  refine ⟨t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact next_bounds h m j hm' hh' hj hk
  · intro i j hi hik hj hjk he
    push_cast at hik hjk
    exact next_inj h m i j hm' hh' hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk ⊢
    have hb:=vSlotShift_bounds h m j B t b hm' hh' hband hj hk
    exact ⟨hb.1,by omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact vSlotShift_inj h m i j B t b e hm' hh' hband hsep hB hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk
    have he:=dLenBlocks_bounds h m j L b hm' hh' hj hk hL
    exact ⟨he.1,by push_cast;have := he.2;omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact dLenBlocks_inj h m i j L b e hm' hh' hi hik hj hjk hL hI he
  · intro a ha
    have ha' : a∈Set.Icc 1 (4*(h:ℤ)) := ⟨ha.1,by have := ha.2;push_cast at *;omega⟩
    obtain ⟨b,j,hj,hjk,he⟩:=dLenBlocks_surj h m a L hm' hh' ha' hO
    exact ⟨b,j,hj,by push_cast;omega,he⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact vLeftShift h m j B L t hm' hh' hj hk hL habs
  · intro j hj hk
    push_cast at hk ⊢
    exact vRightShift h m j B L t hm' hh' hj hk hL habs

#print axioms vSlotShift_bounds
#print axioms vSlotShift_inj
#print axioms qCyclicShift
#print axioms vLeftShift
#print axioms vRightShift
#print axioms dLenBlocks_bounds
#print axioms dLenBlocks_inj
#print axioms dLenBlocks_block
#print axioms dLenBlocks_surj
#print axioms dLenBlocks_low_iff
#print axioms packing_exists
#print axioms certificate
end LowBlockPacking
