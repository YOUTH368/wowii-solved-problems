/- SPDX-License-Identifier: MIT -/
import MultiQuartetMulticycle
import GreedyQuartetPacking
import IntegerSlotTransfer

namespace GreedyQuartetScalar
open Set OddEPG MultiQuartetCore MultiQuartetMulticycle IntegerSlotTransfer
open SmallQuartet (qPos)
open QuartetMulticycle (qPos_endpoint_inj qPos_endpoint)

def Band (h m : ℤ) (c : ℤ → Fin 6) (t : ℤ → ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < m → ∀ a:Fin 4,
    2*h-2*m < t i+MultiQuartetLocal.qVertex i (c i) a ∧ t i+MultiQuartetLocal.qVertex i (c i) a < 6*h-2*m

def Separated (m : ℤ) (c : ℤ → Fin 6) (t : ℤ → ℤ) : Prop :=
  ∀ i j, 0 ≤ i → i < m → 0 ≤ j → j < m → i ≠ j → ∀ a b:Fin 4,
    t i+MultiQuartetLocal.qVertex i (c i) a ≠ t j+MultiQuartetLocal.qVertex j (c j) b

def vSlotShift (h m : ℤ) (c : ℤ → Fin 6) (tshift : ℤ → ℤ) (j : ℤ) (t : Bool) : ℤ :=
  if j < 2*h-2*m then if t then coreMiddle h m j else j
  else tshift (block h m j)+MultiQuartetLocal.qVertex (block h m j) (c (block h m j))
    (qPos false (qIndex h m j)+(if t then 1 else 0))

theorem vSlotShift_bounds (h m j : ℤ) (c : ℤ → Fin 6) (tshift : ℤ → ℤ) (t : Bool) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hband : Band h m c tshift) (hj : 0 ≤ j) (hk : j < 2*h) :
    0 ≤ vSlotShift h m c tshift j t ∧ vSlotShift h m c tshift j t < 8*h+1 := by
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

theorem vSlotShift_inj (h m i j : ℤ) (c : ℤ → Fin 6) (tshift : ℤ → ℤ) (b d : Bool) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hband : Band h m c tshift) (hsep : Separated m c tshift) (hi : 0 ≤ i) (hik : i < 2*h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (he : vSlotShift h m c tshift i b=vSlotShift h m c tshift j d) : i=j ∧ b=d := by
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
    have heq : MultiQuartetLocal.qVertex (block h m j) (c (block h m j)) (qPos false (qIndex h m i)+(if b then 1 else 0)) =
      MultiQuartetLocal.qVertex (block h m j) (c (block h m j)) (qPos false (qIndex h m j)+(if d then 1 else 0)) := by omega
    obtain ⟨hiq,hbd⟩:=qPos_endpoint_inj (qIndex h m i) (qIndex h m j) b d
      (MultiQuartetLocal.qVertex_inj _ hj' _ _ _ heq)
    exact ⟨by have hI:=index_reconstruct h m i; have hJ:=index_reconstruct h m j; rw [hbe,hiq] at hI; omega,hbd⟩

theorem qCyclicShift (h m z : ℤ) (tshift : ℤ → ℤ) (c : Fin 6) (i : Fin 4) (hh : 3*m+1 ≤ h) (hz : 0 ≤ z) (hzm : z < m) :
    cyclicDist (2*h) (tshift z+MultiQuartetLocal.qVertex z c i)
      (tshift z+MultiQuartetLocal.qVertex z c (i+1))=MultiQuartetLocal.qLength z c i := by
  unfold cyclicDist
  rw [show tshift z+MultiQuartetLocal.qVertex z c (i+1)-(tshift z+MultiQuartetLocal.qVertex z c i)=
    MultiQuartetLocal.qVertex z c (i+1)-MultiQuartetLocal.qVertex z c i by ring]
  rw [MultiQuartetLocal.qLength_abs z hz]
  have := MultiQuartetLocal.qLength_bound z c i
  rw [min_eq_left (by omega)]

theorem vLeftShift (h m j : ℤ) (c : ℤ → Fin 6) (tshift : ℤ → ℤ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hj : 0 ≤ j) (hjk : j < 2*h) :
    cyclicDist (2*h) (vSlotShift h m c tshift j false) (vSlotShift h m c tshift j true)=dLen h m c false j := by
  by_cases ht : j < 2*h-2*m
  · simp only [vSlotShift,dLen,if_pos ht,Bool.false_eq_true,if_false,if_true]
    exact coreLeft h m j hm hh hj ht
  · simp only [vSlotShift,dLen,if_neg ht,Bool.false_eq_true,if_false,if_true,add_zero]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclicShift h m _ tshift _ _ hh hz hzm

theorem vRightShift (h m j : ℤ) (c : ℤ → Fin 6) (tshift : ℤ → ℤ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (hj : 0 ≤ j) (hjk : j < 2*h) :
    cyclicDist (2*h) (vSlotShift h m c tshift j true) (vSlotShift h m c tshift (next h m j) false)=dLen h m c true j := by
  by_cases ht : j < 2*h-2*m
  · have hN : next h m j=coreNext h m j := by simp [next,ht]
    have hNlt : coreNext h m j < 2*h-2*m := hN ▸ (next_main h m j hm hh hj ht).2
    simp only [vSlotShift,dLen,if_pos ht,if_true,Bool.false_eq_true,if_false,hN,if_pos hNlt]
    exact coreRight h m j hm hh hj ht
  · obtain ⟨hn,_,hb⟩:=next_block h m j (by omega) hjk
    simp only [vSlotShift,dLen,if_neg ht,if_neg (show ¬next h m j < 2*h-2*m by omega),if_true,Bool.false_eq_true,if_false,add_zero,hb]
    rw [qPos_endpoint,qPos_next h m j hm hh (by omega) hjk]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclicShift h m _ tshift _ _ hh hz hzm


theorem packing_exists (h m : ℕ) (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1) (c : ℤ → Fin 6) :
    ∃ t : ℤ → ℤ, Band h m c t ∧ Separated m c t := by
  classical
  let Q : ℕ → Finset ℤ := fun i => Finset.univ.image (MultiQuartetLocal.qVertex (i:ℤ) (c i))
  have hQ : ∀ i, (Q i).card ≤ 4 := by
    intro i
    calc
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  have hV : ∀ i, ∀ v∈Q i, 0 ≤ v ∧ v ≤ 8*(i:ℤ)+7 := by
    intro i v hv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hv
    exact MultiQuartetLocal.qVertex_bound i (by positivity) (c i) a
  obtain ⟨t,_,hd,hb⟩:=GreedyQuartetPacking.linear_band_pack Q hQ hV (2*(h:ℤ)-2*(m:ℤ)) (2*h) m (by omega)
  refine ⟨fun z => t z.toNat,?_,?_⟩
  · intro i hi him a
    have hi' : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
    have hv : MultiQuartetLocal.qVertex i (c i) a∈Q i.toNat := by
      apply Finset.mem_image.mpr
      exact ⟨a,Finset.mem_univ _,by rw [hi']⟩
    have hbb:=hb i.toNat (by omega) _ hv
    dsimp; omega
  · intro i j hi him hj hjm hne a b he
    have hi' : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
    have hj' : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
    have hva : MultiQuartetLocal.qVertex i (c i) a∈Q i.toNat := by
      apply Finset.mem_image.mpr
      exact ⟨a,Finset.mem_univ _,by rw [hi']⟩
    have hvb : MultiQuartetLocal.qVertex j (c j) b∈Q j.toNat := by
      apply Finset.mem_image.mpr
      exact ⟨b,Finset.mem_univ _,by rw [hj']⟩
    have hA : t i.toNat+MultiQuartetLocal.qVertex i (c i) a ∈
        GreedyQuartetPacking.shifted (t i.toNat) (Q i.toNat) := Finset.mem_image.mpr ⟨_,hva,rfl⟩
    have hB : t j.toNat+MultiQuartetLocal.qVertex j (c j) b ∈
        GreedyQuartetPacking.shifted (t j.toNat) (Q j.toNat) := Finset.mem_image.mpr ⟨_,hvb,rfl⟩
    exact (Finset.disjoint_left.mp (hd i.toNat (by omega) j.toNat (by omega) (by omega))) hA (he.symm ▸ hB)

theorem shifted_certificate (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h) (c : ℤ → Fin 6) (t : ℤ → ℤ)
    (hband : Band h m c t) (hsep : Separated m c t) :
    SlotCertificate (2*h) (next h m) (vSlotShift h m c t) (dLen h m c) := by
  have hm' : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  have hh' : 3*(m:ℤ)+1 ≤ (h:ℤ) := by exact_mod_cast hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact next_bounds h m j hm' hh' hj hk
  · intro i j hi hik hj hjk he
    push_cast at hik hjk
    exact next_inj h m i j hm' hh' hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk ⊢
    have hb:=vSlotShift_bounds h m j c t b hm' hh' hband hj hk
    exact ⟨hb.1,by omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact vSlotShift_inj h m i j c t b e hm' hh' hband hsep hi hik hj hjk he
  · intro j b hj hk
    push_cast at hk
    have he:=dLen_bounds h m j c b hm' hh' hj hk
    exact ⟨he.1,by push_cast;have := he.2;omega⟩
  · intro i j b e hi hik hj hjk he
    push_cast at hik hjk
    exact dLen_inj h m i j c b e hm' hh' hi hik hj hjk he
  · intro a ha
    have ha' : a∈Set.Icc 1 (4*(h:ℤ)) := ⟨ha.1,by have := ha.2;push_cast at *;omega⟩
    obtain ⟨b,j,hj,hjk,he⟩:=dLen_surj h m a c hm' hh' ha'
    exact ⟨b,j,hj,by push_cast;omega,he⟩
  · intro j hj hk
    push_cast at hk ⊢
    exact vLeftShift h m j c t hm' hh' hj hk
  · intro j hj hk
    push_cast at hk ⊢
    exact vRightShift h m j c t hm' hh' hj hk

theorem greedy_certificate (h m : ℕ) (hm : 1 ≤ m) (hh : 3*m+1 ≤ h)
    (hp : 24*(m:ℤ)-16 ≤ 4*(h:ℤ)-1) (c : ℤ → Fin 6) :
    ∃ t:ℤ → ℤ, SlotCertificate (2*h) (next h m) (vSlotShift h m c t) (dLen h m c) := by
  obtain ⟨t,ht,hd⟩:=packing_exists h m hp c
  exact ⟨t,shifted_certificate h m hm hh c t ht hd⟩

#print axioms vSlotShift_bounds
#print axioms vSlotShift_inj
#print axioms qCyclicShift
#print axioms vLeftShift
#print axioms vRightShift
#print axioms packing_exists
#print axioms shifted_certificate
#print axioms greedy_certificate
end GreedyQuartetScalar
