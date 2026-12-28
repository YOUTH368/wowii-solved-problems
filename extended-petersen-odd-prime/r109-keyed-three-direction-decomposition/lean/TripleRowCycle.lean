/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowSecond

namespace TripleRowCycle
open CompositeThreeRowSecond CompositeReservedOrbitCover EPGOrbit CompositeSnakeCover
abbrev G (k : ℕ) := ZMod (4*k+1)

def cutRow (q j i : ℕ) : ℕ :=
  if i<q then 0 else if i<2*q-j then 1 else if i<3*q-j then 2 else 1

def cutCol (q j i : ℕ) : ℕ :=
  if i<q then i+1 else if i<2*q-j then 2*q-i
  else if i<3*q-j then i-(2*q-j)+j+1 else 3*q-i

def cutD (k q c j : ℕ) (z : G k) : G k :=
  point k c (cutRow q j z.val) (cutCol q j z.val)

def inverse (q j r t : ℕ) : ℕ :=
  if r=0 then (if t=0 then q-1 else t-1)
  else if r=1 then (if t=0 then q else if t≤j then 3*q-t else 2*q-t)
  else (if t≤j then t+q else t)+(2*q-j)-(j+1)

theorem cutRow_bound (q j i : ℕ) : cutRow q j i<3 := by
  unfold cutRow
  repeat' first | split | omega

theorem inverse_cutRowCol (q j i : ℕ) (hj : 0<j) (hjq : j+1<q) (hi : i<3*q) :
    inverse q j (cutRow q j i) (cutCol q j i%q)=i := by
  by_cases h0 : i<q
  · simp only [cutRow,cutCol,if_pos h0]
    rw [mod_small q _ (by omega)]
    by_cases hs : i+1<q
    · simp (disch := omega) [inverse,hs]
    · have he : i+1-q=0 := by omega
      simp [inverse,hs,he]
      omega
  by_cases h1 : i<2*q-j
  · simp only [cutRow,cutCol,if_neg h0,if_pos h1]
    rw [mod_small q _ (by omega)]
    by_cases hs : 2*q-i<q
    · rw [if_pos hs]
      change (if 2*q-i=0 then q else if 2*q-i≤j then 3*q-(2*q-i) else 2*q-(2*q-i))=i
      rw [if_neg (by omega),if_neg (by omega)]
      omega
    · have he : 2*q-i-q=0 := by omega
      rw [if_neg hs,he]
      change q=i
      omega
  by_cases h2 : i<3*q-j
  · simp only [cutRow,cutCol,if_neg h0,if_neg h1,if_pos h2]
    rw [mod_small q _ (by omega)]
    by_cases hs : i-(2*q-j)+j+1<q
    · rw [if_pos hs]
      change ((if i-(2*q-j)+j+1≤j then i-(2*q-j)+j+1+q else i-(2*q-j)+j+1)+(2*q-j)-(j+1))=i
      rw [if_neg (by omega)]
      omega
    · rw [if_neg hs]
      change ((if i-(2*q-j)+j+1-q≤j then i-(2*q-j)+j+1-q+q else i-(2*q-j)+j+1-q)+(2*q-j)-(j+1))=i
      rw [if_pos (by omega)]
      omega
  · simp only [cutRow,cutCol,if_neg h0,if_neg h1,if_neg h2]
    rw [Nat.mod_eq_of_lt (by omega)]
    change (if 3*q-i=0 then q else if 3*q-i≤j then 3*q-(3*q-i) else 2*q-(3*q-i))=i
    rw [if_neg (by omega),if_pos (by omega)]
    omega


theorem cutD_bijective (k q c j : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) : Function.Bijective (cutD k q c j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have h := point_eq k q c _ _ _ _ hn (by omega) hc (cutRow_bound q j _) (cutRow_bound q j _) he
  apply ZMod.val_injective
  rw [←inverse_cutRowCol q j x.val hj hjq (by have := x.val_lt; omega),
      ←inverse_cutRowCol q j y.val hj hjq (by have := y.val_lt; omega),h.1,h.2]

def cutH (k c j : ℕ) : Set (G k) :=
  {x | x=point k c 0 0 ∨ x=point k c 0 1 ∨
       x=point k c 1 j ∨ x=point k c 1 (j+1)}

def cutR (k c j : ℕ) : Set (G k) :=
  {x | x=point k c 0 0 ∨ x=point k c 1 0 ∨
       x=point k c 1 j ∨ x=point k c 2 j}

theorem point_not_cutR (k q c j r t : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (_hj : 0<j) (hjq : j+1<q) (hr : r<3)
    (h0 : r=0 → t%q≠0) (h1 : r=1 → t%q≠0)
    (h2 : r=1 → t%q≠j) (h3 : r=2 → t%q≠j) :
    point k c r t ∉ cutR k c j := by
  intro he
  change point k c r t=point k c 0 0 ∨ point k c r t=point k c 1 0 ∨
    point k c r t=point k c 1 j ∨ point k c r t=point k c 2 j at he
  rcases he with he|he|he|he
  · have h := point_eq k q c r 0 t 0 hn (by omega) hc hr (by decide) he
    exact h0 h.1 (by simpa using h.2)
  · have h := point_eq k q c r 1 t 0 hn (by omega) hc hr (by decide) he
    exact h1 h.1 (by simpa using h.2)
  · have h := point_eq k q c r 1 t j hn (by omega) hc hr (by decide) he
    exact h2 h.1 (by simpa [Nat.mod_eq_of_lt (show j<q by omega)] using h.2)
  · have h := point_eq k q c r 2 t j hn (by omega) hc hr (by decide) he
    exact h3 h.1 (by simpa [Nat.mod_eq_of_lt (show j<q by omega)] using h.2)

theorem cut_vertical (k q c j r t : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) (hr : r<3)
    (h0 : r=0 → t%q≠0) (h1 : r=1 → t%q≠0)
    (h2 : r=1 → t%q≠j) (h3 : r=2 → t%q≠j) :
    ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j)
      s(point k c r t,point k c r (t+1)) := by
  right
  exact ⟨_,point_not_cutR k q c j r t hn hc hj hjq hr h0 h1 h2 h3,
    by rw [point_next,orbitEdge]⟩

theorem cut_reverse {k c j : ℕ} {x y : G k}
    (h : ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j) s(x,y)) :
    ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j) s(y,x) := by
  rw [Sym2.eq_swap]; exact h

theorem cut_horizontal (k c j r t : ℕ)
    (h : point k c r t ∈ cutH k c j) :
    ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j)
      s(point k c r t,point k c (r+1) t) := by
  left
  exact ⟨_,h,by rw [point_row,orbitEdge]⟩

theorem D_edge_nat (k q c j i : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) (hi : i<3*q) :
    ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j)
      s(point k c (cutRow q j i) (cutCol q j i),
        point k c (cutRow q j (if i+1=4*k+1 then 0 else i+1))
          (cutCol q j (if i+1=4*k+1 then 0 else i+1))) := by
  by_cases hlast : i+1=4*k+1
  · rw [if_pos hlast]
    simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : 3*q-i=1 := by omega
    rw [he]
    simp only [zero_add]
    apply cut_reverse
    apply cut_horizontal
    simp [cutH]
  rw [if_neg hlast]
  by_cases h0 : i+1<q
  · simp only [cutRow,cutCol,if_pos (show i<q by omega),if_pos h0]
    apply cut_vertical k q c j 0 (i+1) hn hc hj hjq (by decide)
    · intro _
      rw [Nat.mod_eq_of_lt h0]
      omega
    · omega
    · omega
    · omega
  by_cases h1 : i+1=q
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : 2*q-(i+1)=q := by omega
    rw [h1,show 2*q-q=q by omega]
    have hp0 := point_period k q c 0 0 hn
    have hp1 := point_period k q c 1 0 hn
    simp only [zero_add] at hp0 hp1
    rw [hp0,hp1]
    apply cut_horizontal
    simp [cutH]
  by_cases h2 : i+1<2*q-j
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    apply cut_reverse
    have he : 2*q-i=(2*q-(i+1))+1 := by omega
    rw [he]
    apply cut_vertical k q c j 1 _ hn hc hj hjq (by decide)
    · omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  by_cases h3 : i+1=2*q-j
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : 2*q-i=j+1 := by omega
    have he' : i+1-(2*q-j)+j+1=j+1 := by omega
    rw [he,he']
    apply cut_horizontal
    simp [cutH]
  by_cases h4 : i+1<3*q-j
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : i+1-(2*q-j)+j+1=(i-(2*q-j)+j+1)+1 := by omega
    rw [he]
    apply cut_vertical k q c j 2 _ hn hc hj hjq (by decide)
    · omega
    · omega
    · omega
    · intro _
      rw [mod_small q _ (by omega)]
      split <;> omega
  by_cases h5 : i+1=3*q-j
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    have he : i-(2*q-j)+j+1=j+q := by omega
    have he' : 3*q-(i+1)=j := by omega
    rw [he,he',point_period k q c 2 j hn]
    apply cut_reverse
    apply cut_horizontal
    simp [cutH]
  · simp only [cutRow,cutCol]
    repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
    apply cut_reverse
    have he : 3*q-i=(3*q-(i+1))+1 := by omega
    rw [he]
    apply cut_vertical k q c j 1 _ hn hc hj hjq (by decide)
    · omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · omega

theorem cutD_edge_class (k q c j : ℕ) (hn : 4*k+1=3*q)
    (hc : q.Coprime c) (hj : 0<j) (hjq : j+1<q) (z : G k) :
    ComplementClass ((3*c:ℕ):G k) (cutH k c j) (cutR k c j)
      s(cutD k q c j z,cutD k q c j (z+1)) := by
  unfold cutD
  rw [next_val]
  exact D_edge_nat k q c j z.val hn hc hj hjq (by have := z.val_lt; omega)

#print axioms cutD_bijective
#print axioms point_not_cutR
#print axioms cut_vertical
#print axioms cut_horizontal
#print axioms D_edge_nat
#print axioms cutD_edge_class
end TripleRowCycle
