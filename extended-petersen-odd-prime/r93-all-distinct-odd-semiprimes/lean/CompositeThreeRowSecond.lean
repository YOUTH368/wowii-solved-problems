/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowFirst
import CompositeTwistedCoordinates

namespace CompositeThreeRowSecond
open CompositeReservedOrbitCover CompositeThreeRowFirst EPGOrbit CompositeSnakeCover
abbrev G (k : ℕ) := ZMod (4*k+1)

def row (q i : ℕ) : ℕ :=
  if i<q then 0 else if i<2*q-1 then 1 else if i<3*q-1 then 2 else 1

def col (q i : ℕ) : ℕ :=
  if i<q then i+1 else if i=q then 0 else if i<2*q-1 then 2*q-i
  else if i<3*q-1 then i-(2*q-3) else 1

def point (k c r t : ℕ) : G k := (r: G k) + ((3*c:ℕ):G k)*(t:G k)
def threeD (k q c : ℕ) (z : G k) : G k := point k c (row q z.val) (col q z.val)

theorem point_eq (k q c r s t u : ℕ) (hn : 4*k+1=3*q)
    (_hq : 0<q) (hc : q.Coprime c) (hr:r<3) (hs:s<3)
    (he : point k c r t = point k c s u) : r=s ∧ t%q=u%q := by
  have h1 : ((r+3*(c*t):ℕ):G k)=((s+3*(c*u):ℕ):G k) := by
    simpa only [Nat.cast_add,Nat.cast_mul,mul_assoc,point] using he
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
  rw [hn] at hmod
  have hrow := Nat.ModEq.of_mul_right q hmod
  change (r+3*(c*t))%3=(s+3*(c*u))%3 at hrow
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at hrow
  subst s
  have hcol := Nat.ModEq.add_left_cancel' r hmod
  have hcolM := Nat.ModEq.mul_left_cancel' (by decide : 3≠0) hcol
  have hres := Nat.ModEq.cancel_left_of_coprime hc hcolM
  exact ⟨rfl,hres⟩

theorem row_bound (q i : ℕ) : row q i<3 := by
  unfold row
  repeat' first | split | omega

theorem mod_small (q t : ℕ) (ht:t<2*q) :
    t%q=(if t<q then t else t-q) := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

def inverse (q r t : ℕ) : ℕ :=
  if r=0 then (if t=0 then q-1 else t-1)
  else if r=1 then (if t=0 then q else if t=1 then 3*q-1 else 2*q-t)
  else (if t<2 then t+q else t)+(2*q-3)

theorem inverse_row_col (q i : ℕ) (hq : 7≤q) (hi:i<3*q) :
    inverse q (row q i) (col q i%q)=i := by
  by_cases ha : i<q
  · simp only [row,col,if_pos ha]
    rw [mod_small q _ (by omega)]
    by_cases ha' : i+1<q
    · simp (disch := omega) [inverse,ha']
    · have heq : i+1-q=0 := by omega
      simp [inverse,ha',heq]
      omega
  by_cases hb : i=q
  · subst i
    simp (disch := omega) [row,col,inverse]
  by_cases hd : i<2*q-1
  · simp only [row,col,if_neg ha,if_neg hb,if_pos hd]
    rw [Nat.mod_eq_of_lt (by omega : 2*q-i<q)]
    have h0 : 2*q-i≠0 := by omega
    have h1 : 2*q-i≠1 := by omega
    simp [inverse,h0,h1]
    omega
  by_cases he : i<3*q-1
  · simp only [row,col,if_neg ha,if_neg hb,if_neg hd,if_pos he]
    rw [mod_small q _ (by omega)]
    by_cases hm : i-(2*q-3)<q
    · have h2 : ¬i-(2*q-3)<2 := by omega
      simp [inverse,hm,h2]
      omega
    · have h2 : i-(2*q-3)-q<2 := by omega
      simp [inverse,hm,h2]
      omega
  · simp only [row,col,if_neg ha,if_neg hb,if_neg hd,if_neg he,
      Nat.mod_eq_of_lt (show 1<q by omega)]
    simp [inverse]
    omega

theorem row_col_injective (q i j : ℕ) (hq : 7≤q) (hi : i<3*q) (hj : j<3*q)
    (hr : row q i=row q j) (hc : col q i%q=col q j%q) : i=j := by
  rw [←inverse_row_col q i hq hi,←inverse_row_col q j hq hj,hr,hc]

theorem threeD_bijective (k q c : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q)
    (hc : q.Coprime c) : Function.Bijective (threeD k q c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have h := point_eq k q c _ _ _ _ hn (by omega) hc (row_bound q _) (row_bound q _) he
  apply ZMod.val_injective
  exact row_col_injective q _ _ hq (by have := x.val_lt; omega) (by have := y.val_lt; omega) h.1 h.2

end CompositeThreeRowSecond

namespace CompositeThreeRowSecond
open CompositeReservedOrbitCover CompositeThreeRowFirst EPGOrbit CompositeSnakeCover

theorem point_period (k q c r t : ℕ) (hn : 4*k+1=3*q) :
    point k c r (t+q)=point k c r t := by
  have hzero : ((3:ℕ):G k)*(q:G k)=0 := by
    rw [←Nat.cast_mul,←hn]; exact ZMod.natCast_self _
  unfold point
  push_cast at hzero ⊢
  calc
    _ = (r:G k)+3*(c:G k)*(t:G k)+(c:G k)*(3*(q:G k)) := by ring
    _ = _ := by rw [hzero,mul_zero,add_zero]

theorem point_next (k c r t : ℕ) :
    point k c r (t+1)=point k c r t+((3*c:ℕ):G k) := by
  unfold point; push_cast; ring

theorem point_row (k c r t : ℕ) :
    point k c (r+1) t=point k c r t+1 := by
  unfold point; push_cast; ring

theorem point_not_R (k q c r t : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q)
    (hc : q.Coprime c) (hr:r<3)
    (h0 : r=0 → t%q≠0) (h1 : r=1 → t%q≠0)
    (h2 : r=1 → t%q≠1) (h3 : r=2 → t%q≠1) :
    point k c r t ∉ threeR k (3*c) := by
  intro he
  change point k c r t=0 ∨ point k c r t=1 ∨
    point k c r t=((3*c+1:ℕ):G k) ∨ point k c r t=((3*c+2:ℕ):G k) at he
  rcases he with he|he|he|he
  · have h := point_eq k q c r 0 t 0 hn (by omega) hc hr (by decide) (by simpa [point] using he)
    exact h0 h.1 (by simpa using h.2)
  · have h := point_eq k q c r 1 t 0 hn (by omega) hc hr (by decide) (by simpa [point] using he)
    exact h1 h.1 (by simpa using h.2)
  · have h := point_eq k q c r 1 t 1 hn (by omega) hc hr (by decide)
      (by simpa [point,Nat.cast_add,add_comm] using he)
    exact h2 h.1 (by simpa [Nat.mod_eq_of_lt (show 1<q by omega)] using h.2)
  · have h := point_eq k q c r 2 t 1 hn (by omega) hc hr (by decide)
      (by simpa [point,Nat.cast_add,add_comm] using he)
    exact h3 h.1 (by simpa [Nat.mod_eq_of_lt (show 1<q by omega)] using h.2)

theorem vertical_class (k q c r t : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q)
    (hc : q.Coprime c) (hr:r<3) (h0 : r=0 → t%q≠0) (h1 : r=1 → t%q≠0)
    (h2 : r=1 → t%q≠1) (h3 : r=2 → t%q≠1) :
    ComplementClass ((3*c:ℕ):G k) (threeH k (3*c)) (threeR k (3*c))
      s(point k c r t,point k c r (t+1)) := by
  right
  exact ⟨_,point_not_R k q c r t hn hq hc hr h0 h1 h2 h3,by rw [point_next,orbitEdge]⟩

theorem reverse_class {k a : ℕ} {x y : G k}
    (h : ComplementClass (a:G k) (threeH k a) (threeR k a) s(x,y)) :
    ComplementClass (a:G k) (threeH k a) (threeR k a) s(y,x) := by
  rw [Sym2.eq_swap]; exact h

theorem horizontal_class (k c r t : ℕ)
    (h : point k c r t ∈ threeH k (3*c)) :
    ComplementClass ((3*c:ℕ):G k) (threeH k (3*c)) (threeR k (3*c))
      s(point k c r t, point k c (r+1) t) := by
  left
  exact ⟨_,h,by rw [point_row,orbitEdge]⟩

end CompositeThreeRowSecond

namespace CompositeThreeRowSecond
open CompositeReservedOrbitCover CompositeThreeRowFirst EPGOrbit CompositeSnakeCover

theorem D_edge_nat (k q c i : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q)
    (hc : q.Coprime c) (hi : i<3*q) :
    ComplementClass ((3*c:ℕ):G k) (threeH k (3*c)) (threeR k (3*c))
      s(point k c (row q i) (col q i),
        point k c (row q (if i+1=4*k+1 then 0 else i+1))
          (col q (if i+1=4*k+1 then 0 else i+1))) := by
  by_cases hlast : i+1=4*k+1
  · rw [if_pos hlast]
    simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    simp only [zero_add]
    apply reverse_class
    apply horizontal_class
    simp [threeH,point]
  rw [if_neg hlast]
  by_cases h0 : i+1<q
  · simp only [row,col,if_pos (show i<q by omega),if_pos h0]
    apply vertical_class k q c 0 (i+1) hn hq hc (by decide)
    · intro _
      rw [Nat.mod_eq_of_lt h0]
      omega
    · omega
    · omega
    · omega
  by_cases h1 : i+1=q
  · simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    rw [h1]
    have hp := point_period k q c 0 0 hn
    rw [zero_add] at hp
    rw [hp]
    apply horizontal_class
    simp [threeH,point]
  by_cases h2 : i=q
  · subst i
    have hr0 : row q q=1 := by simp (disch := omega) [row]
    have hr1 : row q (q+1)=1 := by simp (disch := omega) [row]
    have hc0 : col q q=0 := by simp [col]
    have hc1 : col q (q+1)=q-1 := by
      unfold col
      rw [if_neg (show ¬q+1<q by omega),if_neg (show q+1≠q by omega),
        if_pos (show q+1<2*q-1 by omega)]
      omega
    rw [hr0,hr1,hc0,hc1]
    apply reverse_class
    have he : q-1+1=q := by omega
    have hp := point_period k q c 1 0 hn
    rw [zero_add] at hp
    rw [←hp,←he]
    apply vertical_class k q c 1 _ hn hq hc (by decide)
    · omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  by_cases h3 : i+1<2*q-1
  · simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    apply reverse_class
    have he : 2*q-i=(2*q-(i+1))+1 := by omega
    rw [he]
    apply vertical_class k q c 1 _ hn hq hc (by decide)
    · omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  by_cases h4 : i+1=2*q-1
  · simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : 2*q-i=2 := by omega
    have he' : i+1-(2*q-3)=2 := by omega
    rw [he,he']
    apply horizontal_class
    change point k c 1 2=0 ∨ point k c 1 2=((3*c:ℕ):G k) ∨
      point k c 1 2=((3*c+1:ℕ):G k) ∨ point k c 1 2=((2*(3*c)+1:ℕ):G k)
    right; right; right
    unfold point
    push_cast
    ring
  by_cases h5 : i+1<3*q-1
  · simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : i+1-(2*q-3)=(i-(2*q-3))+1 := by omega
    rw [he]
    apply vertical_class k q c 2 _ hn hq hc (by decide)
    · omega
    · omega
    · omega
    · intro _
      rw [mod_small q _ (by omega)]
      split <;> omega
  · simp only [row,col]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : i-(2*q-3)=q+1 := by omega
    rw [he,add_comm q 1,point_period k q c 2 1 hn]
    apply reverse_class
    apply horizontal_class
    simp [threeH,point,Nat.cast_add,add_comm]

theorem threeD_edge_class (k q c : ℕ) (hn : 4*k+1=3*q) (hq : 7≤q)
    (hc : q.Coprime c) (z : G k) :
    ComplementClass ((3*c:ℕ):G k) (threeH k (3*c)) (threeR k (3*c))
      s(threeD k q c z,threeD k q c (z+1)) := by
  unfold threeD
  rw [next_val]
  exact D_edge_nat k q c z.val hn hq hc (by have := z.val_lt; omega)

#print axioms point_eq
#print axioms row_col_injective
#print axioms threeD_bijective
#print axioms point_period
#print axioms point_not_R
#print axioms vertical_class
#print axioms horizontal_class
#print axioms D_edge_nat
#print axioms threeD_edge_class

end CompositeThreeRowSecond
