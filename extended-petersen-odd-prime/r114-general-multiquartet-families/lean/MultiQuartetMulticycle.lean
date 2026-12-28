/- SPDX-License-Identifier: MIT -/
import MultiQuartetCore
import MultiQuartetLocal
import MultiQuartetPacking
import QuartetMulticycle

namespace MultiQuartetMulticycle
open Set OddEPG MultiQuartetCore MultiQuartetPacking
open SmallQuartet (qPos qPos_inj qPos_onto)
open QuartetMulticycle (qPos_endpoint_inj qPos_endpoint)

def block (h m j : ℤ) : ℤ := (j-(2*h-2*m))/2
def qIndex (h m j : ℤ) : Fin 2 := ⟨((j-(2*h-2*m))%2).toNat, by omega⟩

def next (h m j : ℤ) : ℤ :=
  if j < 2*h-2*m then coreNext h m j
  else if (j-(2*h-2*m))%2=0 then j+1 else j-1

def vSlot (h m : ℤ) (c : ℤ→Fin 6) (j : ℤ) (t : Bool) : ℤ :=
  if j < 2*h-2*m then if t then coreMiddle h m j else j
  else shift h m (block h m j)+MultiQuartetLocal.qVertex (block h m j) (c (block h m j))
    (qPos false (qIndex h m j)+(if t then 1 else 0))

def dLen (h m : ℤ) (c : ℤ→Fin 6) (b : Bool) (j : ℤ) : ℤ :=
  if j < 2*h-2*m then coreLength h m b j
  else MultiQuartetLocal.qLength (block h m j) (c (block h m j)) (qPos b (qIndex h m j))

theorem block_bounds (h m j : ℤ) (hj : 2*h-2*m≤j) (hk : j < 2*h) : 0≤block h m j ∧ block h m j<m := by
  unfold block; omega

theorem index_val (h m j : ℤ) : ((qIndex h m j).val : ℤ)=(j-(2*h-2*m))%2 := by
  change (((j-(2*h-2*m))%2).toNat:ℤ)=(j-(2*h-2*m))%2
  exact Int.toNat_of_nonneg (by omega)

theorem index_reconstruct (h m j : ℤ) : j=2*h-2*m+2*block h m j+((qIndex h m j).val : ℤ) := by
  rw [index_val]; unfold block; omega

theorem block_index (h m i : ℤ) (t : Fin 2) : block h m (2*h-2*m+2*i+(t.val : ℤ))=i ∧
    qIndex h m (2*h-2*m+2*i+(t.val : ℤ))=t := by
  constructor
  · unfold block; have := t.isLt; omega
  · apply Fin.ext
    have h := index_val h m (2*h-2*m+2*i+(t.val : ℤ))
    have := t.isLt
    omega

theorem next_bounds (h m j : ℤ) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0 ≤ j) (hk : j < 2*h) :
    0≤next h m j ∧ next h m j < 2*h := by
  unfold next coreNext
  split <;> split <;> omega

theorem next_inj (h m i j : ℤ) (_hm : 1≤m) (_hh : 3*m+1≤h) (_hi : 0 ≤ i) (_hik : i < 2*h)
    (_hj : 0 ≤ j) (_hjk : j < 2*h) (he : next h m i=next h m j) : i=j := by
  unfold next coreNext at he
  omega

theorem next_main (h m j : ℤ) (_hm : 1≤m) (_hh : 3*m+1≤h) (hj : 0 ≤ j) (hk : j < 2*h-2*m) :
    0≤next h m j ∧ next h m j < 2*h-2*m := by
  unfold next coreNext
  rw [if_pos hk]; split <;> omega

theorem next_block (h m j : ℤ) (hj : 2*h-2*m≤j) (hk : j < 2*h) :
    2*h-2*m≤next h m j ∧ next h m j < 2*h ∧ block h m (next h m j)=block h m j := by
  unfold next block
  rw [if_neg (by omega)]
  split <;> omega

theorem qPos_next (h m j : ℤ) (_hm : 1≤m) (_hh : 3*m+1≤h) (hj : 2*h-2*m≤j) (_hk : j < 2*h) :
    qPos false (qIndex h m (next h m j))=qPos true (qIndex h m j)+1 := by
  have hn' : (next h m j-(2*h-2*m))%2+(j-(2*h-2*m))%2=1 := by
    unfold next
    rw [if_neg (by omega)]
    split <;> omega
  rw [←index_val h m (next h m j),←index_val h m j] at hn'
  have hn : (qIndex h m (next h m j)).val+(qIndex h m j).val=1 := by omega
  generalize qIndex h m (next h m j)=u at hn ⊢
  generalize qIndex h m j=v at hn ⊢
  revert hn
  fin_cases u <;> fin_cases v <;> decide

theorem coreMiddle_low (h m j : ℤ) (hm : 1≤m) (_hh : 3*m+1≤h) (hj : 0 ≤ j) (_hk : j < 2*h-2*m) :
    2*h-2*m≤coreMiddle h m j := by
  by_cases ht : j+1<2*h-2*m
  · have := coreMiddle_regular_bounds h m j hm hj ht
    omega
  · simp [coreMiddle,ht]

theorem core_extreme (h m j : ℤ) (hm : 1≤m) (hj : 0 ≤ j) (hk : j < 2*h-2*m) (t : Bool) :
    (if t then coreMiddle h m j else j)≤2*h-2*m ∨ 6*h-2*m≤(if t then coreMiddle h m j else j) := by
  cases t
  · left; simp; omega
  · simp only [if_true]
    by_cases ht : j+1<2*h-2*m
    · exact Or.inr (coreMiddle_regular_bounds h m j hm hj ht).1
    · exact Or.inl (by simp [coreMiddle,ht])

theorem vSlot_bounds (h m j : ℤ) (c : ℤ→Fin 6) (t : Bool) (hm : 1≤m) (hh : 3*m+1≤h)
    (hp : 4*m*(m+1)≤4*h-1) (hj : 0 ≤ j) (hk : j < 2*h) :
    0≤vSlot h m c j t ∧ vSlot h m c j t<8*h+1 := by
  unfold vSlot
  by_cases ht : j < 2*h-2*m
  · rw [if_pos ht]
    cases t
    · simp; omega
    · simp only [if_true]
      by_cases ht':j+1<2*h-2*m
      · have := coreMiddle_regular_bounds h m j hm hj ht'
        omega
      · simp [coreMiddle,ht']; omega
  · rw [if_neg ht]
    obtain ⟨hi,him⟩:=block_bounds h m j (by omega) hk
    have hv := MultiQuartetLocal.qVertex_bound (block h m j) hi (c (block h m j))
      (qPos false (qIndex h m j)+(if t then 1 else 0))
    have := shift_bounds h m (block h m j) _ hm hh hp hi him hv.1 hv.2
    omega

theorem vSlot_inj (h m i j : ℤ) (c : ℤ→Fin 6) (b d : Bool) (hm : 1≤m) (hh : 3*m+1≤h)
    (hp : 4*m*(m+1)≤4*h-1) (hi : 0 ≤ i) (hik : i < 2*h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (he : vSlot h m c i b=vSlot h m c j d) : i=j ∧ b=d := by
  by_cases h1 : i < 2*h-2*m <;> by_cases h2 : j < 2*h-2*m
  · simp only [vSlot,if_pos h1,if_pos h2] at he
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
  · simp only [vSlot,if_pos h1,if_neg h2] at he
    have hh':=core_extreme h m i hm hi h1 b
    obtain ⟨hj',hjm⟩:=block_bounds h m j (by omega) hjk
    have hv:=MultiQuartetLocal.qVertex_bound (block h m j) hj' (c (block h m j)) (qPos false (qIndex h m j)+(if d then 1 else 0))
    have := shift_bounds h m (block h m j) _ hm hh hp hj' hjm hv.1 hv.2
    omega
  · simp only [vSlot,if_neg h1,if_pos h2] at he
    have hh':=core_extreme h m j hm hj h2 d
    obtain ⟨hi',him⟩:=block_bounds h m i (by omega) hik
    have hv:=MultiQuartetLocal.qVertex_bound (block h m i) hi' (c (block h m i)) (qPos false (qIndex h m i)+(if b then 1 else 0))
    have := shift_bounds h m (block h m i) _ hm hh hp hi' him hv.1 hv.2
    omega
  · simp only [vSlot,if_neg h1,if_neg h2] at he
    obtain ⟨hi',_⟩:=block_bounds h m i (by omega) hik
    obtain ⟨hj',_⟩:=block_bounds h m j (by omega) hjk
    have hv:=MultiQuartetLocal.qVertex_bound (block h m i) hi' (c (block h m i)) (qPos false (qIndex h m i)+(if b then 1 else 0))
    have hw:=MultiQuartetLocal.qVertex_bound (block h m j) hj' (c (block h m j)) (qPos false (qIndex h m j)+(if d then 1 else 0))
    have hbe : block h m i=block h m j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have := shift_order h m (block h m i) (block h m j) _ _ hi' hlt hv.1 hv.2 hw.1 hw.2
        omega
      · have := shift_order h m (block h m j) (block h m i) _ _ hj' hgt hw.1 hw.2 hv.1 hv.2
        omega
    rw [hbe] at he
    have heq : MultiQuartetLocal.qVertex (block h m j) (c (block h m j)) (qPos false (qIndex h m i)+(if b then 1 else 0)) =
      MultiQuartetLocal.qVertex (block h m j) (c (block h m j)) (qPos false (qIndex h m j)+(if d then 1 else 0)) := by omega
    obtain ⟨hiq,hbd⟩:=qPos_endpoint_inj (qIndex h m i) (qIndex h m j) b d
      (MultiQuartetLocal.qVertex_inj _ hj' _ _ _ heq)
    exact ⟨by have hI:=index_reconstruct h m i; have hJ:=index_reconstruct h m j; rw [hbe,hiq] at hI; omega,hbd⟩

theorem dLen_bounds (h m j : ℤ) (c : ℤ→Fin 6) (b : Bool) (hm : 1≤m) (hh : 3*m+1≤h)
    (hj : 0 ≤ j) (hk : j < 2*h) : dLen h m c b j∈Icc 1 (4*h) := by
  unfold dLen
  by_cases ht : j < 2*h-2*m
  · rw [if_pos ht]
    exact (coreLength_bounds h m j hm hh hj ht b).1
  · rw [if_neg ht,mem_Icc]
    have hB:=block_bounds h m j (by omega) hk
    have hQ:=MultiQuartetLocal.qLength_bound (block h m j) (c (block h m j)) (qPos b (qIndex h m j))
    omega

theorem dLen_inj (h m i j : ℤ) (c : ℤ→Fin 6) (b d : Bool) (hm : 1≤m) (hh : 3*m+1≤h)
    (hi : 0 ≤ i) (hik : i < 2*h) (hj : 0 ≤ j) (hjk : j < 2*h)
    (he : dLen h m c b i=dLen h m c d j) : b=d ∧ i=j := by
  by_cases h1 : i < 2*h-2*m <;> by_cases h2 : j < 2*h-2*m
  · simp only [dLen,if_pos h1,if_pos h2] at he
    exact coreLength_inj h m i j hm hh hi h1 hj h2 b d he
  · simp only [dLen,if_pos h1,if_neg h2] at he
    have hB:=(coreLength_bounds h m i hm hh hi h1 b).2
    have hQ:=MultiQuartetLocal.qLength_bound (block h m j) (c (block h m j)) (qPos d (qIndex h m j))
    have hidx:=block_bounds h m j (by omega) hjk
    rw [mem_Icc] at hB
    omega
  · simp only [dLen,if_neg h1,if_pos h2] at he
    have hB:=(coreLength_bounds h m j hm hh hj h2 d).2
    have hQ:=MultiQuartetLocal.qLength_bound (block h m i) (c (block h m i)) (qPos b (qIndex h m i))
    have hidx:=block_bounds h m i (by omega) hik
    rw [mem_Icc] at hB
    omega
  · simp only [dLen,if_neg h1,if_neg h2] at he
    have hQ:=MultiQuartetLocal.qLength_bound (block h m i) (c (block h m i)) (qPos b (qIndex h m i))
    have hR:=MultiQuartetLocal.qLength_bound (block h m j) (c (block h m j)) (qPos d (qIndex h m j))
    have hbe : block h m i=block h m j := by omega
    rw [hbe] at he
    obtain ⟨hb,hidx⟩:=qPos_inj b d (qIndex h m i) (qIndex h m j) (MultiQuartetLocal.qLength_inj _ _ _ _ he)
    exact ⟨hb,by have hI:=index_reconstruct h m i; have hJ:=index_reconstruct h m j; rw [hbe,hidx] at hI; omega⟩

theorem dLen_block (h m z : ℤ) (c : ℤ→Fin 6) (b : Bool) (i : Fin 2) (hz : 0≤z) (_hzm : z<m) :
    dLen h m c b (2*h-2*m+2*z+i.val)=MultiQuartetLocal.qLength z (c z) (qPos b i) := by
  have hB:=block_index h m z i
  unfold dLen
  rw [if_neg (by have := i.isLt; omega),hB.1,hB.2]

theorem dLen_block_iff (h m z a : ℤ) (c : ℤ→Fin 6) (b : Bool) (hm : 1≤m) (hh : 3*m+1≤h)
    (hz : 0≤z) (hzm : z<m) (ha : 4*z+2≤a) (hb : a≤4*z+5) :
    (∃ j,0 ≤ j ∧ j < 2*h ∧ dLen h m c b j=a) ↔ ∃ i : Fin 2,MultiQuartetLocal.qLength z (c z) (qPos b i)=a := by
  constructor
  · rintro ⟨j,hj,hjk,he⟩
    by_cases ht : j < 2*h-2*m
    · have hB:=(coreLength_bounds h m j hm hh hj ht b).2
      rw [mem_Icc] at hB
      rw [dLen,if_pos ht] at he
      omega
    · rw [dLen,if_neg ht] at he
      have hQ:=MultiQuartetLocal.qLength_bound (block h m j) (c (block h m j)) (qPos b (qIndex h m j))
      have hbe : block h m j=z := by omega
      rw [hbe] at he
      exact ⟨qIndex h m j,he⟩
  · rintro ⟨i,hi⟩
    let j:=2*h-2*m+2*z+(i.val : ℤ)
    have hj : 2*h-2*m≤j ∧ j < 2*h := by dsimp [j]; have := i.isLt; omega
    exact ⟨j,by omega,hj.2,by dsimp [j]; rw [dLen_block h m z c b i hz hzm,hi]⟩

theorem dLen_surj (h m a : ℤ) (c : ℤ→Fin 6) (hm : 1≤m) (hh : 3*m+1≤h) (ha : a∈Icc 1 (4*h)) :
    ∃ b j,0 ≤ j ∧ j < 2*h ∧ dLen h m c b j=a := by
  by_cases hq : a∈Icc 2 (4*m+1)
  · have hqa:=mem_Icc.mp hq
    let z:=(a-2)/4
    have hz : 0≤z ∧ z<m ∧4*z+2≤a ∧a≤4*z+5 := by dsimp [z]; omega
    obtain ⟨p,hp⟩:=MultiQuartetLocal.qLength_onto z a (c z) hz.2.2.1 hz.2.2.2
    obtain ⟨b,i,hi⟩:=qPos_onto p
    obtain ⟨j,hj,hjk,hE⟩:=(dLen_block_iff h m z a c b hm hh hz.1 hz.2.1 hz.2.2.1 hz.2.2.2).mpr ⟨i,hi ▸ hp⟩
    exact ⟨b,j,hj,hjk,hE⟩
  · obtain ⟨b,j,hj,hjk,he⟩:=coreLength_surj h m a hm hh ha hq
    exact ⟨b,j,hj,by omega,by simp [dLen,hjk,he]⟩

theorem qCyclic (h m z : ℤ) (c : Fin 6) (i : Fin 4) (hh : 3*m+1≤h) (hz : 0≤z) (hzm : z<m) :
    cyclicDist (2*h) (shift h m z+MultiQuartetLocal.qVertex z c i)
      (shift h m z+MultiQuartetLocal.qVertex z c (i+1))=MultiQuartetLocal.qLength z c i := by
  unfold cyclicDist
  rw [show shift h m z+MultiQuartetLocal.qVertex z c (i+1)-(shift h m z+MultiQuartetLocal.qVertex z c i)=
    MultiQuartetLocal.qVertex z c (i+1)-MultiQuartetLocal.qVertex z c i by ring]
  rw [MultiQuartetLocal.qLength_abs z hz]
  have := MultiQuartetLocal.qLength_bound z c i
  rw [min_eq_left (by omega)]

theorem vLeft (h m j : ℤ) (c : ℤ→Fin 6) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0 ≤ j) (hjk : j < 2*h) :
    cyclicDist (2*h) (vSlot h m c j false) (vSlot h m c j true)=dLen h m c false j := by
  by_cases ht : j < 2*h-2*m
  · simp only [vSlot,dLen,if_pos ht,Bool.false_eq_true,if_false,if_true]
    exact coreLeft h m j hm hh hj ht
  · simp only [vSlot,dLen,if_neg ht,Bool.false_eq_true,if_false,if_true,add_zero]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclic h m _ _ _ hh hz hzm

theorem vRight (h m j : ℤ) (c : ℤ→Fin 6) (hm : 1≤m) (hh : 3*m+1≤h) (hj : 0 ≤ j) (hjk : j < 2*h) :
    cyclicDist (2*h) (vSlot h m c j true) (vSlot h m c (next h m j) false)=dLen h m c true j := by
  by_cases ht : j < 2*h-2*m
  · have hN : next h m j=coreNext h m j := by simp [next,ht]
    have hNlt : coreNext h m j < 2*h-2*m := hN ▸ (next_main h m j hm hh hj ht).2
    simp only [vSlot,dLen,if_pos ht,if_true,Bool.false_eq_true,if_false,hN,if_pos hNlt]
    exact coreRight h m j hm hh hj ht
  · obtain ⟨hn,_,hb⟩:=next_block h m j (by omega) hjk
    simp only [vSlot,dLen,if_neg ht,if_neg (show ¬next h m j < 2*h-2*m by omega),if_true,Bool.false_eq_true,if_false,add_zero,hb]
    rw [qPos_endpoint,qPos_next h m j hm hh (by omega) hjk]
    obtain ⟨hz,hzm⟩:=block_bounds h m j (by omega) hjk
    exact qCyclic h m _ _ _ hh hz hzm

#print axioms next_bounds
#print axioms next_inj
#print axioms block_index
#print axioms vSlot_bounds
#print axioms vSlot_inj
#print axioms dLen_bounds
#print axioms dLen_inj
#print axioms dLen_block
#print axioms dLen_block_iff
#print axioms dLen_surj
#print axioms vLeft
#print axioms vRight
end MultiQuartetMulticycle
