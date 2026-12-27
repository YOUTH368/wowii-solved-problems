/- SPDX-License-Identifier: MIT -/
import CompositeReservedOrbitCover
import CompositeSnakeCover

namespace CompositeThreeRowFirst
open CompositeReservedOrbitCover EPGOrbit CompositeSnakeCover
abbrev G (k : ℕ) := ZMod (4*k+1)

/-- The four +1 origins removed by two adjacent square switches. -/
def threeH (k a : ℕ) : Set (G k) :=
  {x | x=0 ∨ x=(a:G k) ∨ x=((a+1:ℕ):G k) ∨ x=((2*a+1:ℕ):G k)}

/-- The four +a origins inserted into the horizontal cycle. -/
def threeR (k a : ℕ) : Set (G k) :=
  {x | x=0 ∨ x=1 ∨ x=((a+1:ℕ):G k) ∨ x=((a+2:ℕ):G k)}

/-- The first cyclic permutation, reversing both intervals of the
ordinary +1 cycle and inserting four +a chords. -/
def threeCIndex (a i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ a then a+1-i
  else if a+2 ≤ i ∧ i ≤ 2*a+1 then 3*a+3-i else i

theorem threeCIndex_involutive (a : ℕ) : Function.Involutive (threeCIndex a) := by
  intro i
  unfold threeCIndex
  by_cases h1 : 1 ≤ i ∧ i ≤ a
  · rw [if_pos h1,if_pos (by omega)]
    omega
  · by_cases h2 : a+2 ≤ i ∧ i ≤ 2*a+1
    · rw [if_neg h1,if_pos h2,if_neg (by omega),if_pos (by omega)]
      omega
    · rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2]

theorem threeCIndex_bound (a N i : ℕ) (hn : 2*a+2<N) (hi : i<N) :
    threeCIndex a i<N := by
  unfold threeCIndex
  split
  · omega
  · split <;> omega

def threeC (k a : ℕ) (z : G k) : G k := threeCIndex a z.val

theorem threeC_bijective (k a : ℕ) (hn : 2*a+2<4*k+1) :
    Function.Bijective (threeC k a) := by
  have hinv : Function.Involutive (threeC k a) := by
    intro z
    change ((threeCIndex a ((threeCIndex a z.val:ℕ):G k).val:ℕ):G k)=z
    rw [ZMod.val_natCast_of_lt (threeCIndex_bound a _ _ hn z.val_lt),threeCIndex_involutive]
    exact ZMod.natCast_zmod_val z
  exact ⟨hinv.injective,hinv.surjective⟩

theorem nat_origin_not_threeH (k a x : ℕ) (hn : 2*a+2<4*k+1)
    (hx : x<4*k+1) (h0 : x≠0) (h1 : x≠a) (h2 : x≠a+1) (h3 : x≠2*a+1) :
    (x:G k)∉threeH k a := by
  intro he
  change (x:G k)=0 ∨ (x:G k)=(a:G k) ∨ (x:G k)=((a+1:ℕ):G k) ∨
    (x:G k)=((2*a+1:ℕ):G k) at he
  rcases he with he|he|he|he
  · have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_zero] at hv
    exact h0 hv
  · have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt (by omega)] at hv
    exact h1 hv
  · have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt (by omega)] at hv
    exact h2 hv
  · have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt (by omega)] at hv
    exact h3 hv

theorem orbitEdge_nat_forward {k x y d : ℕ} (he : y=x+d) :
    s((x:G k),(y:G k))=orbitEdge (d:G k) (x:G k) := by
  simp [orbitEdge,he,Nat.cast_add]

theorem orbitEdge_nat_backward {k x y d : ℕ} (he : x=y+d) :
    s((x:G k),(y:G k))=orbitEdge (d:G k) (y:G k) := by
  rw [orbitEdge,Sym2.eq_iff]
  right
  exact ⟨by rw [he,Nat.cast_add],rfl⟩

theorem threeC_edge_class_nat (k a i : ℕ) (ha : 3≤a) (hn : 2*a+2<4*k+1)
    (hi : i<4*k+1) :
    MixedClass (a:G k) (threeH k a) (threeR k a)
      s((threeCIndex a i:G k),(threeCIndex a (if i+1=4*k+1 then 0 else i+1):G k)) := by
  by_cases hlast : i+1=4*k+1
  · rw [if_pos hlast]
    have hci : threeCIndex a i=i := by
      unfold threeCIndex
      rw [if_neg (by omega),if_neg (by omega)]
    have hc0 : threeCIndex a 0=0 := by simp [threeCIndex]
    rw [hci,hc0]
    left
    refine ⟨(i:G k),nat_origin_not_threeH k a i hn hi (by omega) (by omega) (by omega) (by omega),?_⟩
    have hz : (i:G k)+1=0 := by
      calc
        _=((i+1:ℕ):G k) := by push_cast; rfl
        _=0 := by rw [hlast]; exact ZMod.natCast_self _
    rw [orbitEdge,hz]
    rfl
  rw [if_neg hlast]
  have hin : i+1<4*k+1 := by omega
  by_cases h0 : i=0
  · subst i
    have hc0 : threeCIndex a 0=0 := by simp [threeCIndex]
    have hc1 : threeCIndex a 1=a := by unfold threeCIndex; rw [if_pos (by omega)]; omega
    rw [hc0,zero_add,hc1]
    right
    exact ⟨0,by simp [threeR],by simp [orbitEdge]⟩
  by_cases hA : i<a
  · have hc : threeCIndex a i=a+1-i := by unfold threeCIndex; rw [if_pos (by omega)]
    have hcn : threeCIndex a (i+1)=a-i := by unfold threeCIndex; rw [if_pos (by omega)]; omega
    rw [hc,hcn]
    left
    refine ⟨((a-i:ℕ):G k),nat_origin_not_threeH k a (a-i) hn (by omega)
      (by omega) (by omega) (by omega) (by omega),?_⟩
    simpa using (orbitEdge_nat_backward (k:=k) (x:=a+1-i) (y:=a-i) (d:=1) (by omega))
  by_cases heA : i=a
  · subst i
    have hc : threeCIndex a a=1 := by unfold threeCIndex; rw [if_pos (by omega)]; omega
    have hcn : threeCIndex a (a+1)=a+1 := by unfold threeCIndex; rw [if_neg (by omega),if_neg (by omega)]
    rw [hc,hcn]
    right
    refine ⟨1,by simp [threeR],?_⟩
    simp [orbitEdge,Nat.cast_add,add_comm]
  by_cases hs : i=a+1
  · subst i
    have hc : threeCIndex a (a+1)=a+1 := by unfold threeCIndex; rw [if_neg (by omega),if_neg (by omega)]
    have hcn : threeCIndex a (a+1+1)=2*a+1 := by unfold threeCIndex; rw [if_neg (by omega),if_pos (by omega)]; omega
    rw [hc,hcn]
    right
    refine ⟨((a+1:ℕ):G k),by simp [threeR],?_⟩
    exact orbitEdge_nat_forward (by omega)
  by_cases hB : i<2*a+1
  · have hc : threeCIndex a i=3*a+3-i := by unfold threeCIndex; rw [if_neg (by omega),if_pos (by omega)]
    have hcn : threeCIndex a (i+1)=3*a+2-i := by unfold threeCIndex; rw [if_neg (by omega),if_pos (by omega)]; omega
    rw [hc,hcn]
    left
    refine ⟨((3*a+2-i:ℕ):G k),nat_origin_not_threeH k a (3*a+2-i) hn (by omega)
      (by omega) (by omega) (by omega) (by omega),?_⟩
    simpa using (orbitEdge_nat_backward (k:=k) (x:=3*a+3-i) (y:=3*a+2-i) (d:=1) (by omega))
  by_cases heB : i=2*a+1
  · subst i
    have hc : threeCIndex a (2*a+1)=a+2 := by unfold threeCIndex; rw [if_neg (by omega),if_pos (by omega)]; omega
    have hcn : threeCIndex a (2*a+1+1)=2*a+2 := by unfold threeCIndex; rw [if_neg (by omega),if_neg (by omega)]
    rw [hc,hcn]
    right
    exact ⟨((a+2:ℕ):G k),by simp [threeR],orbitEdge_nat_forward (by omega)⟩
  · have hc : threeCIndex a i=i := by unfold threeCIndex; rw [if_neg (by omega),if_neg (by omega)]
    have hcn : threeCIndex a (i+1)=i+1 := by unfold threeCIndex; rw [if_neg (by omega),if_neg (by omega)]
    rw [hc,hcn]
    left
    refine ⟨(i:G k),nat_origin_not_threeH k a i hn hi (by omega) (by omega) (by omega) (by omega),?_⟩
    simpa using (orbitEdge_nat_forward (k:=k) (x:=i) (y:=i+1) (d:=1) rfl)

theorem threeC_edge_class (k a : ℕ) (ha : 3≤a) (hn : 2*a+2<4*k+1) (z : G k) :
    MixedClass (a:G k) (threeH k a) (threeR k a) s(threeC k a z,threeC k a (z+1)) := by
  unfold threeC
  rw [next_val]
  exact threeC_edge_class_nat k a z.val ha hn z.val_lt

#print axioms threeCIndex_involutive
#print axioms threeCIndex_bound
#print axioms threeC_bijective
#print axioms nat_origin_not_threeH
#print axioms threeC_edge_class_nat
#print axioms threeC_edge_class
end CompositeThreeRowFirst
