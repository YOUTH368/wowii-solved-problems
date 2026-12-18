/- SPDX-License-Identifier: MIT
Standalone, exact rational checks of finite numerical claims in the paper.
Uses only Lean core. No floating point, Mathlib, or native compilation.
The bounds on pi are input endpoints, not a proof of the value of pi.
-/
import Init

namespace VarianceNumerics

/- All decimal constants used as arguments of short or long are scaled
   by S = 10^6, except for b = bn/bd. No truncated divisions are used. -/
def S : Nat := 1000000
def lo : Nat := 3141592
def hi : Nat := 3141600

def short (m A H : Nat) : Prop :=
  4*m*A*S + 4*A^2*H < 2*S^3

def long (m Csq bn bd L : Nat) : Prop :=
  Csq < 2*S ∧
  Csq*(bn*S+L*bd) < 2*S*L*bd + m^2*bd

/- left/S ≤ N/(D*pi) ≤ right/S by cross multiplication. -/
def brackets (N D left right : Nat) : Prop :=
  left*D*hi < N*S^2 ∧ N*S^2 < right*D*lo

theorem two :
    brackets 128 45 905412 905416 ∧
    32*3*S^2 < (3*465103+2*S)*9*lo ∧
    hi^2 < 6*1644942*S ∧
    short 905416 465103 360000 ∧
    long 905412 1644942 1 2 8000 := by
  unfold brackets short long S lo hi
  decide

theorem three :
    4*36*9*20*100 + 4*9^2*18*35 < 2*35*20^2*100 ∧
    16*(3*100+4*5)*35^2 < 2*9*4*5*35^2 + 36^2*5*9*100 := by
  decide

theorem four :
    brackets 16384 4725 1103741 1103745 ∧
    brackets 2048 525 1241708 1241713 ∧
    64^2*S^3 < 1844498*15^2*lo^2 ∧
    short 1103745 441713 63000 ∧
    long 1103741 1844498 2 3 74000 := by
  unfold brackets short long S lo hi
  decide

/- 2A<0.8835, 2(A-p'(1))>0.10, and
   (3/4)^3 * 0.06 > (0.005 * 9 * pi)^2.  The last inequality
   2 > 2 * 1.104 * 0.879 + 0.879^2 * 0.074 closes the gap. -/
theorem bridge :
    2*441713 < 883500 ∧
    2*11*1241708 > 16*(1600000+100000) ∧
    3^3*6*1000^2*S^2 > 4^3*100*(5*9*hi)^2 ∧
    2*1104*879*1000 + 879^2*74 < 2*1000^3 := by
  unfold S hi
  decide

/- If q ≥ N/D then J_d ≥ 4d(N/D)(N/D-d/(d+1))/(2d+1).
   Check q>5/4 and J_d > Jm/1000. -/
def base (d N D Jm : Nat) : Prop :=
  4*N > 5*D ∧
  4*d*N*N*(d+1)*1000 > 4*d*N*d*D*1000 + Jm*(2*d+1)*D^2*(d+1)

theorem odd_even_bases : base 5 80 63 1007 ∧ base 6 (32768*S) (8085*hi) 1031 := by
  unfold base S hi
  decide

#print axioms two
#print axioms three
#print axioms four
#print axioms bridge
#print axioms odd_even_bases
end VarianceNumerics
