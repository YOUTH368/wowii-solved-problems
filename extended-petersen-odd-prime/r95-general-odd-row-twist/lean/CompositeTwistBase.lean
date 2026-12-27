/- SPDX-License-Identifier: MIT -/
import CompositeTwistedCoordinates
import CompositeThreeRowFirst

namespace CompositeTwistBase
open EPGOrbit

/-- Two-edge switch in the ordinary unit cycle. For the nonparallel
case 2 ≤ a ≤ m−2, the two new direction-a edges have origins 0 and 1. -/
def revIndex (a i : ℕ) : ℕ := if 1 ≤ i  ∧  i ≤ a then a+1-i else i

def revCycle (m a : ℕ) (z : ZMod m) : ZMod m := revIndex a z.val

def BaseFirst {m : ℕ} (a : ZMod m) (e : Sym2 (ZMod m)) : Prop :=
  (∃ x, x ≠ 0  ∧  x ≠ a  ∧  e=orbitEdge 1 x)  ∨ 
  (∃ x, (x=0  ∨  x=1)  ∧  e=orbitEdge a x)

def BaseSecond {m : ℕ} (a : ZMod m) (e : Sym2 (ZMod m)) : Prop :=
  (∃ x, (x=0  ∨  x=a)  ∧  e=orbitEdge 1 x)  ∨ 
  (∃ x, x ≠ 0  ∧  x ≠ 1  ∧  e=orbitEdge a x)

theorem revIndex_involutive (a : ℕ) : Function.Involutive (revIndex a) := by
  intro i
  unfold revIndex
  by_cases hi : 1 ≤ i  ∧  i ≤ a
  · rw [if_pos hi,if_pos (by omega)]
    omega
  · rw [if_neg hi,if_neg hi]

theorem revIndex_bound (a m i : ℕ) (ha : a < m) (hi : i < m) :
    revIndex a i < m := by
  unfold revIndex
  split  <;> omega

theorem revCycle_bijective (m a : ℕ) [NeZero m] (ha : a < m) :
    Function.Bijective (revCycle m a) := by
  have hinv : Function.Involutive (revCycle m a) := by
    intro z
    change ((revIndex a ((revIndex a z.val:ℕ):ZMod m).val:ℕ):ZMod m)=z
    rw [ZMod.val_natCast_of_lt (revIndex_bound a m z.val ha z.val_lt),revIndex_involutive]
    exact ZMod.natCast_zmod_val z
  exact ⟨hinv.injective,hinv.surjective⟩

theorem base_next_val {m : ℕ} [NeZero m] (z : ZMod m) :
    (z+1).val=if z.val+1=m then 0 else z.val+1 := by
  have hz := z.val_lt
  have he : z+1=((z.val+1:ℕ):ZMod m) := by simp
  rw [he]
  split
  · rename_i hh
    rw [hh,ZMod.natCast_self,ZMod.val_zero]
  · apply ZMod.val_natCast_of_lt
    omega

theorem base_nat_ne {m x a : ℕ} [NeZero m] (hx : x < m) (ha : a < m) (hne : x ≠ a) :
    (x:ZMod m) ≠ (a:ZMod m) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt ha] at hv
  exact hne hv

theorem base_edge_nat_forward {m x y d : ℕ} (he : y=x+d) :
    s((x:ZMod m),(y:ZMod m))=orbitEdge (d:ZMod m) (x:ZMod m) := by
  simp [orbitEdge,he,Nat.cast_add]

theorem base_edge_nat_backward {m x y d : ℕ} (he : x=y+d) :
    s((x:ZMod m),(y:ZMod m))=orbitEdge (d:ZMod m) (y:ZMod m) := by
  rw [orbitEdge,Sym2.eq_iff]
  right
  exact ⟨by rw [he,Nat.cast_add],rfl⟩

theorem revCycle_first_nat (m a i : ℕ) [NeZero m] (ha : 2 ≤ a) (ham : a+1 < m)
    (hi : i < m) : BaseFirst (a:ZMod m)
      s((revIndex a i:ZMod m),(revIndex a (if i+1=m then 0 else i+1):ZMod m)) := by
  by_cases hlast : i+1=m
  · rw [if_pos hlast]
    have he : revIndex a i=i := by unfold revIndex; rw [if_neg (by omega)]
    rw [he,show revIndex a 0=0 by simp [revIndex]]
    left
    refine ⟨(i:ZMod m),(by simpa only [Nat.cast_zero] using base_nat_ne (m:=m) (x:=i) (a:=0) hi (by omega) (by omega)),base_nat_ne (m:=m) (x:=i) (a:=a) hi (by omega) (by omega),?_⟩
    have hz : (i:ZMod m)+1=0 := by
      calc
        _=((i+1:ℕ):ZMod m) := by push_cast; rfl
        _=0 := by rw [hlast]; exact ZMod.natCast_self _
    rw [orbitEdge,hz,Nat.cast_zero]
  rw [if_neg hlast]
  by_cases h0 : i=0
  · subst i
    rw [show revIndex a 0=0 by simp [revIndex],show revIndex a (0+1)=a by unfold revIndex; rw [if_pos (by omega)]; omega]
    right
    exact ⟨0,Or.inl rfl,by simp [orbitEdge]⟩
  by_cases hA : i < a
  · have he : revIndex a i=a+1-i := by unfold revIndex; rw [if_pos (by omega)]
    have hf : revIndex a (i+1)=a-i := by unfold revIndex; rw [if_pos (by omega)]; omega
    rw [he,hf]
    left
    refine ⟨((a-i:ℕ):ZMod m),(by simpa only [Nat.cast_zero] using base_nat_ne (m:=m) (x:=a-i) (a:=0) (by omega) (by omega) (by omega)),
      base_nat_ne (m:=m) (x:=a-i) (a:=a) (by omega) (by omega) (by omega),?_⟩
    simpa using (base_edge_nat_backward (m:=m) (x:=a+1-i) (y:=a-i) (d:=1) (by omega))
  by_cases heA : i=a
  · subst i
    have he : revIndex a a=1 := by unfold revIndex; rw [if_pos (by omega)]; omega
    have hf : revIndex a (a+1)=a+1 := by unfold revIndex; rw [if_neg (by omega)]
    rw [he,hf]
    right
    exact ⟨1,Or.inr rfl,by simp [orbitEdge,Nat.cast_add,add_comm]⟩
  · have he : revIndex a i=i := by unfold revIndex; rw [if_neg (by omega)]
    have hf : revIndex a (i+1)=i+1 := by unfold revIndex; rw [if_neg (by omega)]
    rw [he,hf]
    left
    refine ⟨(i:ZMod m),(by simpa only [Nat.cast_zero] using base_nat_ne (m:=m) (x:=i) (a:=0) hi (by omega) (by omega)),
      base_nat_ne (m:=m) (x:=i) (a:=a) hi (by omega) (by omega),?_⟩
    simpa using (base_edge_nat_forward (m:=m) (x:=i) (y:=i+1) (d:=1) rfl)

theorem revCycle_first (m a : ℕ) [NeZero m] (ha : 2 ≤ a) (ham : a+1 < m)
    (z : ZMod m) : BaseFirst (a:ZMod m) s(revCycle m a z,revCycle m a (z+1)) := by
  unfold revCycle
  rw [base_next_val]
  exact revCycle_first_nat m a z.val ha ham z.val_lt

theorem base_scale_edge {m : ℕ} (u d x y z : ZMod m)
    (h : s(x,y)=orbitEdge d z) :
    s(x*u,y*u)=orbitEdge (d*u) (z*u) := by
  rcases Sym2.eq_iff.mp h with h|h
  · rw [h.1,h.2,orbitEdge,add_mul]
  · rw [h.1,h.2,orbitEdge,add_mul,Sym2.eq_swap]

/-- Scaling the same switched cycle with inverse direction by a unit
interchanges the two edge classes exactly. -/
theorem base_scale_complement {m : ℕ} (a b : ZMod m) (hab : b*a=1)
    (x y : ZMod m) (h : BaseFirst b s(x,y)) :
    BaseSecond a s(x*a,y*a) := by
  rcases h with ⟨z,hz0,hzb,h⟩|⟨z,hz,h⟩
  · right
    refine ⟨z*a,?_,?_,?_⟩
    · intro he
      apply hz0
      calc
        z=z*a*b := by rw [mul_assoc,mul_comm a b,hab,mul_one]
        _=0 := by rw [he,zero_mul]
    · intro he
      apply hzb
      calc
        z=z*a*b := by rw [mul_assoc,mul_comm a b,hab,mul_one]
        _=b := by rw [he,one_mul]
    · simpa only [one_mul] using base_scale_edge a 1 x y z h
  · left
    refine ⟨z*a,?_,?_⟩
    · rcases hz with rfl|rfl
      · exact Or.inl (zero_mul _)
      · exact Or.inr (one_mul _)
    · simpa only [hab] using base_scale_edge a b x y z h

theorem base_mul_bijective {m : ℕ} (a b : ZMod m) (hab : b*a=1) :
    Function.Bijective (fun x : ZMod m => x*a) := by
  have hrev : Function.LeftInverse (fun x : ZMod m => x*b) (fun x : ZMod m => x*a) := by
    intro x
    change x*a*b=x
    rw [mul_assoc,mul_comm a b,hab,mul_one]
  have hright : Function.RightInverse (fun x : ZMod m => x*b) (fun x : ZMod m => x*a) := by
    intro x
    change x*b*a=x
    rw [mul_assoc,hab,mul_one]
  exact ⟨hrev.injective,hright.surjective⟩

/-- Both base Hamilton permutations for a nonparallel invertible twist,
with fully explicit complementary edge-origin classes. The base is the
single-row torus before adding pairs of rows. -/
theorem base_switched_cycles (m a b : ℕ) [NeZero m]
    (ha : 2 ≤ a) (ham : a+1 < m) (hb : 2 ≤ b) (hbm : b+1 < m)
    (hab : (b:ZMod m)*(a:ZMod m)=1) :
    ∃ C D : ZMod m → ZMod m, Function.Bijective C  ∧  Function.Bijective D  ∧ 
      (∀ z, BaseFirst (a:ZMod m) s(C z,C (z+1)))  ∧ 
      (∀ z, BaseSecond (a:ZMod m) s(D z,D (z+1))) := by
  refine ⟨revCycle m a,fun z=>revCycle m b z*(a:ZMod m),
    revCycle_bijective m a (by omega),(base_mul_bijective (a:ZMod m) (b:ZMod m) hab).comp
      (revCycle_bijective m b (by omega)),revCycle_first m a ha ham,?_⟩
  intro z
  exact base_scale_complement (a:ZMod m) (b:ZMod m) hab _ _ (revCycle_first m b hb hbm z)

#print axioms revIndex_involutive
#print axioms revIndex_bound
#print axioms revCycle_bijective
#print axioms base_next_val
#print axioms revCycle_first_nat
#print axioms revCycle_first
#print axioms base_scale_edge
#print axioms base_scale_complement
#print axioms base_mul_bijective
#print axioms base_switched_cycles
end CompositeTwistBase
