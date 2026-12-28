/- SPDX-License-Identifier: MIT -/
import CompositeThreeRowFirst

namespace TripleGreenCycle
open EPGOrbit CompositeSnakeCover
abbrev G (k : ℕ) := ZMod (4*k+1)

/-- Reverse one interval, then its strictly nested subinterval. -/
def oneIndex (a b i : ℕ) : ℕ :=
  if i=0 then 0 else if i<a-b then a+1-i
  else if i<a then i-(a-b)+2 else 1

def greenIndex (a b i : ℕ) : ℕ :=
  if i≤a then oneIndex a b i
  else if i≤2*a+1 then (a+1)+oneIndex a b (i-(a+1))
  else i

def green (k a b : ℕ) (z : G k) : G k := greenIndex a b z.val

theorem oneIndex_bound (a b i : ℕ) (hb : 1≤b) (hab : b+2≤a) (hi : i≤a) :
    oneIndex a b i≤a := by
  unfold oneIndex
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem oneIndex_inj (a b i j : ℕ) (_hb : 1≤b) (_hab : b+2≤a)
    (hi : i≤a) (hj : j≤a) (he : oneIndex a b i=oneIndex a b j) : i=j := by
  unfold oneIndex at he
  split at he <;> split at he <;> try omega
  all_goals repeat' first | split at he | omega

theorem greenIndex_bound (a b N i : ℕ) (hb : 1≤b) (hab : b+2≤a)
    (hn : 2*a+2<N) (hi : i<N) : greenIndex a b i<N := by
  unfold greenIndex
  split
  · have := oneIndex_bound a b i hb hab (by omega)
    omega
  split
  · have := oneIndex_bound a b (i-(a+1)) hb hab (by omega)
    omega
  · omega

theorem greenIndex_inj (a b i j : ℕ) (hb : 1≤b) (hab : b+2≤a)
    (he : greenIndex a b i=greenIndex a b j) : i=j := by
  unfold greenIndex at he
  by_cases hi : i≤a <;> by_cases hj : j≤a
  · simp only [if_pos hi,if_pos hj] at he
    exact oneIndex_inj a b i j hb hab hi hj he
  · simp only [if_pos hi,if_neg hj] at he
    have := oneIndex_bound a b i hb hab hi
    split at he <;> omega
  · simp only [if_neg hi,if_pos hj] at he
    have := oneIndex_bound a b j hb hab hj
    split at he <;> omega
  · simp only [if_neg hi,if_neg hj] at he
    by_cases hi2 : i≤2*a+1 <;> by_cases hj2 : j≤2*a+1
    · simp only [if_pos hi2,if_pos hj2] at he
      have h := oneIndex_inj a b (i-(a+1)) (j-(a+1)) hb hab (by omega) (by omega) (by omega)
      omega
    · simp only [if_pos hi2,if_neg hj2] at he
      have := oneIndex_bound a b (i-(a+1)) hb hab (by omega)
      omega
    · simp only [if_neg hi2,if_pos hj2] at he
      have := oneIndex_bound a b (j-(a+1)) hb hab (by omega)
      omega
    · simpa only [if_neg hi2,if_neg hj2] using he

theorem green_bijective (k a b : ℕ) (hb : 1≤b) (hab : b+2≤a) (hn : 2*a+2<4*k+1) :
    Function.Bijective (green k a b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have h:= congrArg ZMod.val he
  change ((greenIndex a b x.val:ℕ):G k).val=((greenIndex a b y.val:ℕ):G k).val at h
  rw [ZMod.val_natCast_of_lt (greenIndex_bound a b _ _ hb hab hn x.val_lt),
      ZMod.val_natCast_of_lt (greenIndex_bound a b _ _ hb hab hn y.val_lt)] at h
  exact ZMod.val_injective _ (greenIndex_inj a b _ _ hb hab h)

/-- Canonical origins of the four rectangular switches. -/
def unitCut (a b x : ℕ) : Prop :=
  x=0 ∨ x=a ∨ x=a+1 ∨ x=2*a+1 ∨ x=1 ∨ x=b+1 ∨ x=a+2 ∨ x=a+b+2

def largeCut (a x : ℕ) : Prop := x=0 ∨ x=1 ∨ x=a+1 ∨ x=a+2
def smallCut (a x : ℕ) : Prop := x=1 ∨ x=2 ∨ x=a+2 ∨ x=a+3

def goodNat (a b x y : ℕ) : Prop :=
  (y=x+1 ∧ ¬unitCut a b x) ∨ (x=y+1 ∧ ¬unitCut a b y) ∨
  (y=x+a ∧ largeCut a x) ∨ (x=y+a ∧ largeCut a y) ∨
  (y=x+b ∧ smallCut a x) ∨ (x=y+b ∧ smallCut a y)

set_option maxHeartbeats 2000000 in
theorem green_edge_nat (a b i : ℕ) (hb : 1≤b) (hab : b+3≤a) :
    goodNat a b (greenIndex a b i) (greenIndex a b (i+1)) := by
  unfold greenIndex oneIndex
  unfold goodNat unitCut largeCut smallCut
  repeat' first | split | omega

def goodZ (k a b : ℕ) (e : Sym2 (G k)) : Prop :=
  (∃ x : ℕ, x<4*k+1 ∧ ¬unitCut a b x ∧ e=orbitEdge (1:G k) (x:G k)) ∨
  (∃ x : ℕ, largeCut a x ∧ e=orbitEdge (a:G k) (x:G k)) ∨
  (∃ x : ℕ, smallCut a x ∧ e=orbitEdge (b:G k) (x:G k))

theorem green_edge_class (k a b : ℕ) (hb : 1≤b) (hab : b+3≤a)
    (hn : 2*a+2<4*k+1) (z : G k) :
    goodZ k a b s(green k a b z,green k a b (z+1)) := by
  unfold green
  rw [next_val]
  by_cases hlast : z.val+1=4*k+1
  · rw [if_pos hlast]
    have h0 : greenIndex a b 0=0 := by simp [greenIndex,oneIndex]
    have hZ : greenIndex a b z.val=z.val := by
      unfold greenIndex
      rw [if_neg (by omega),if_neg (by omega)]
    rw [h0,hZ]
    left
    refine ⟨z.val,z.val_lt,?_,?_⟩
    · unfold unitCut
      omega
    · have hz : (z.val:G k)+1=0 := by
        calc
          _=((z.val+1:ℕ):G k) := by push_cast; rfl
          _=0 := by rw [hlast]; exact ZMod.natCast_self _
      rw [orbitEdge,hz]
      rfl
  rw [if_neg hlast]
  have hnext : z.val+1<4*k+1 := by have := z.val_lt; omega
  have hx := greenIndex_bound a b _ z.val hb (by omega) hn z.val_lt
  have hy := greenIndex_bound a b _ (z.val+1) hb (by omega) hn hnext
  rcases green_edge_nat a b z.val hb hab with h|h|h|h|h|h
  · exact Or.inl ⟨_,hx,h.2,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩
  · exact Or.inl ⟨_,hy,h.2,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩
  · exact Or.inr (Or.inl ⟨_,h.2,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
  · exact Or.inr (Or.inl ⟨_,h.2,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)
  · exact Or.inr (Or.inr ⟨_,h.2,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
  · exact Or.inr (Or.inr ⟨_,h.2,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)

#print axioms green_bijective
#print axioms green_edge_nat
#print axioms green_edge_class
end TripleGreenCycle
