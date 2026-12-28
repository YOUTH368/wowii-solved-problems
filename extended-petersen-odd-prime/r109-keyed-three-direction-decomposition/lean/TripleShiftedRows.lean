/- SPDX-License-Identifier: MIT -/
import TripleRowCycle

namespace TripleShiftedRows
open TripleRowCycle CompositeThreeRowSecond CompositeReservedOrbitCover EPGOrbit
abbrev G (k : ℕ) := ZMod (4*k+1)

def shiftedD (k q c j : ℕ) (t : G k) (z : G k) : G k := cutD k q c j z+t

def shiftedH {k : ℕ} (d A t : G k) : Set (G k) :=
  {x | x=t ∨ x=t+d ∨ x=t+1+A ∨ x=t+1+A+d}

def shiftedR {k : ℕ} (A t : G k) : Set (G k) :=
  {x | x=t ∨ x=t+1 ∨ x=t+1+A ∨ x=t+2+A}

theorem shiftedD_bijective (k q c j : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) (t : G k) :
    Function.Bijective (shiftedD k q c j t) := by
  have h := cutD_bijective k q c j hn hc hj hjq
  refine ⟨?_,?_⟩
  · intro x y he
    exact h.1 (add_right_cancel he)
  · intro y
    obtain ⟨x,hx⟩ := h.2 (y-t)
    exact ⟨x,by simp [shiftedD,hx]⟩

theorem shiftedH_iff (k c j : ℕ) (x t A : G k) (hA : ((3*c:ℕ):G k)*(j:G k)=A) :
    x+t∈shiftedH ((3*c:ℕ):G k) A t ↔ x∈cutH k c j := by
  change (x+t=t ∨ x+t=t+((3*c:ℕ):G k) ∨ x+t=t+1+A ∨ x+t=t+1+A+((3*c:ℕ):G k)) ↔
    (x=point k c 0 0 ∨ x=point k c 0 1 ∨ x=point k c 1 j ∨ x=point k c 1 (j+1))
  simp only [point,Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,zero_add,mul_one,Nat.cast_add,mul_add,hA]
  have he (y : G k) : x+t=t+y ↔ x=y := by
    rw [add_comm t y]
    constructor
    · exact add_right_cancel
    · intro h; rw [h]
  have h0 := he 0
  simp only [add_zero] at h0
  rw [h0]
  rw [he,show t+1+A=t+(1+A) by ring,he,
    show t+(1+A)+((3*c:ℕ):G k)=t+(1+(A+((3*c:ℕ):G k))) by ring,he]


theorem shiftedR_iff (k c j : ℕ) (x t A : G k) (hA : ((3*c:ℕ):G k)*(j:G k)=A) :
    x+t∈shiftedR A t ↔ x∈cutR k c j := by
  change (x+t=t ∨ x+t=t+1 ∨ x+t=t+1+A ∨ x+t=t+2+A) ↔
    (x=point k c 0 0 ∨ x=point k c 1 0 ∨ x=point k c 1 j ∨ x=point k c 2 j)
  simp only [point,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,hA]
  have he (y : G k) : x+t=t+y ↔ x=y := by
    rw [add_comm t y]
    constructor
    · exact add_right_cancel
    · intro h; rw [h]
  have h0 := he 0
  simp only [add_zero] at h0
  rw [h0]
  rw [he,show t+1+A=t+(1+A) by ring,he,
    show t+2+A=t+(2+A) by ring,he]


theorem shifted_edge_class (k q c j : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) (t A : G k)
    (hA : ((3*c:ℕ):G k)*(j:G k)=A) (z : G k) :
    ComplementClass ((3*c:ℕ):G k) (shiftedH ((3*c:ℕ):G k) A t) (shiftedR A t)
      s(shiftedD k q c j t z,shiftedD k q c j t (z+1)) := by
  have h := cutD_edge_class k q c j hn hc hj hjq z
  rcases h with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · left
    refine ⟨x+t,(shiftedH_iff k c j x t A hA).mpr hx,?_⟩
    have hh := congrArg (Sym2.map (fun y : G k=>y+t)) he
    simpa [shiftedD,orbitEdge,add_assoc,add_left_comm,add_comm] using hh
  · right
    refine ⟨x+t,fun hh=>hx ((shiftedR_iff k c j x t A hA).mp hh),?_⟩
    have hh := congrArg (Sym2.map (fun y : G k=>y+t)) he
    simpa [shiftedD,orbitEdge,add_assoc,add_left_comm,add_comm] using hh

#print axioms shiftedD_bijective
#print axioms shiftedH_iff
#print axioms shiftedR_iff
#print axioms shifted_edge_class
end TripleShiftedRows
