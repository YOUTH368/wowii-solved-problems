/- SPDX-License-Identifier: MIT -/
import PacketPlaced
namespace IndependentPlaced
open Finset PacketPath PacketCuts PacketPlaced
def finish (s c:ℕ) := s+3*c-1
def path2 (b c s i:ℕ) : ℕ :=
  if i < 3*b then path b i
  else if s ≤ i ∧ i ≤ finish s c then s+path c (i-s)
  else i

theorem path2_left (b c s i:ℕ) (hi:i<3*b) : path2 b c s i=path b i:=if_pos hi

theorem path2_right (b c s i:ℕ) (hs:3*b≤s) (hi:s≤i) (hf:i≤finish s c) :
    path2 b c s i=s+path c (i-s) := by
  simp [path2,show ¬ i<3*b by omega, hi,hf]

theorem path2_other (b c s i:ℕ) (hl:3*b≤i) (hr:i<s ∨ finish s c<i) :
    path2 b c s i=i := by
  unfold path2
  rw [if_neg (by omega),if_neg (by omega)]

theorem path2_bounds (b c s n i:ℕ) (hb:3≤b) (hc:3≤c) (hbo:b%2=1) (hco:c%2=1)
    (hs:3*b≤s) (hf:finish s c<n) (hi:i<n) : path2 b c s i<n := by
  by_cases hl:i<3*b
  · rw [path2_left _ _ _ _ hl]
    have :=path_bounds b i hb hbo hl
    unfold finish at hf
    omega
  by_cases hr:s≤i ∧ i≤finish s c
  · rw [path2_right _ _ _ _ hs hr.1 hr.2]
    have :=path_bounds c (i-s) hc hco (by unfold finish at hr;omega)
    unfold finish at hf
    omega
  · rw [path2_other _ _ _ _ (by omega) (by omega)]
    exact hi

theorem segment_class (b c s i:ℕ) (hb:3≤b) (hc:3≤c) (hbo:b%2=1) (hco:c%2=1)
    (hs:3*b≤s) :
    (path2 b c s i<3*b ↔ i<3*b) ∧
    (s≤path2 b c s i ∧ path2 b c s i≤finish s c ↔ s≤i ∧ i≤finish s c) := by
  by_cases hl:i<3*b
  · rw [path2_left _ _ _ _ hl]
    have :=path_bounds b i hb hbo hl
    omega
  by_cases hr:s≤i ∧ i≤finish s c
  · rw [path2_right _ _ _ _ hs hr.1 hr.2]
    have :=path_bounds c (i-s) hc hco (by unfold finish at hr;omega)
    unfold finish at *
    omega
  · rw [path2_other _ _ _ _ (by omega) (by omega)]
    tauto

theorem path2_inj (b c s i j:ℕ) (hb:3≤b) (hc:3≤c) (hbo:b%2=1) (hco:c%2=1)
    (hs:3*b≤s) (he:path2 b c s i=path2 b c s j) : i=j := by
  have hi:=segment_class b c s i hb hc hbo hco hs
  have hj:=segment_class b c s j hb hc hbo hco hs
  by_cases hl:i<3*b
  · have hjl:j<3*b:=hj.1.mp (he ▸ hi.1.mpr hl)
    rw [path2_left _ _ _ _ hl,path2_left _ _ _ _ hjl] at he
    exact path_inj b i j hb hbo hl hjl he
  have hjl:¬j<3*b:=fun h=>hl (hi.1.mp (he.symm ▸ hj.1.mpr h))
  by_cases hr:s≤i ∧ i≤finish s c
  · have hjr:s≤j ∧ j≤finish s c:=hj.2.mp (he ▸ hi.2.mpr hr)
    rw [path2_right _ _ _ _ hs hr.1 hr.2,path2_right _ _ _ _ hs hjr.1 hjr.2] at he
    have :=path_inj c (i-s) (j-s) hc hco
      (by unfold finish at hr;omega) (by unfold finish at hjr;omega) (by omega)
    omega
  · have hjr:¬(s≤j ∧ j≤finish s c):=fun h=>hr (hi.2.mp (he.symm ▸ hj.2.mpr h))
    rw [path2_other _ _ _ _ (by omega) (by omega),path2_other _ _ _ _ (by omega) (by omega)] at he
    exact he

def rightUnit (s c:ℕ) := moved s (unitStarts c)
def rightVert (s c:ℕ) := moved s (vertStarts c)
def Good2 (b c s x y:ℕ) : Prop :=
  (y=x+1 ∧ x∉unitStarts b ∧ x∉rightUnit s c) ∨
  (x=y+1 ∧ y∉unitStarts b ∧ y∉rightUnit s c) ∨
  (y=x+b ∧ x∈vertStarts b) ∨ (x=y+b ∧ y∈vertStarts b) ∨
  (y=x+c ∧ x∈rightVert s c) ∨ (x=y+c ∧ y∈rightVert s c)

theorem good2_edge (b c s i:ℕ) (hb:3≤b) (hc:3≤c) (hbo:b%2=1) (hco:c%2=1)
    (hs:3*b≤s) : Good2 b c s (path2 b c s i) (path2 b c s (i+1)) := by
  by_cases hl:i+1<3*b
  · rw [path2_left _ _ _ _ (by omega),path2_left _ _ _ _ hl]
    have hg:=path_edge b i hb hbo hl
    have hx:=path_bounds b i hb hbo (by omega)
    have hy:=path_bounds b (i+1) hb hbo hl
    rcases hg with h|h|h|h
    · exact Or.inl ⟨h.1,fun hh=>h.2 ((unit_mem b _ hb).mp hh),fun hh=>by have :=(moved_mem.mp hh).1;omega⟩
    · exact Or.inr (Or.inl ⟨h.1,fun hh=>h.2 ((unit_mem b _ hb).mp hh),fun hh=>by have :=(moved_mem.mp hh).1;omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,(vert_mem b _).mpr h.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,(vert_mem b _).mpr h.2⟩)))
  by_cases hr:s≤i ∧ i+1≤finish s c
  · rw [path2_right _ _ _ _ hs hr.1 (by omega),path2_right _ _ _ _ hs (by omega) hr.2,
      show i+1-s=i-s+1 by omega]
    have hg:=path_edge c (i-s) hc hco (by unfold finish at hr;omega)
    rcases hg with h|h|h|h
    · refine Or.inl ⟨by omega,fun hh=>by have :=unit_bound b _ hb hh;omega,?_⟩
      intro hh
      have hh':path c (i-s)∈unitStarts c:=by simpa only [Nat.add_sub_cancel_left] using (moved_mem.mp hh).2
      exact h.2 ((unit_mem c _ hc).mp hh')
    · refine Or.inr (Or.inl ⟨by omega,fun hh=>by have :=unit_bound b _ hb hh;omega,?_⟩)
      intro hh
      have hh':path c (i-s+1)∈unitStarts c:=by simpa only [Nat.add_sub_cancel_left] using (moved_mem.mp hh).2
      exact h.2 ((unit_mem c _ hc).mp hh')
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,moved_mem.mpr
        ⟨by omega,by rw [Nat.add_sub_cancel_left];exact (vert_mem c _).mpr h.2⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,moved_mem.mpr
        ⟨by omega,by rw [Nat.add_sub_cancel_left];exact (vert_mem c _).mpr h.2⟩⟩))))
  have hi:path2 b c s i=i:=by
    by_cases h:i<3*b
    · rw [show i=3*b-1 by omega,path2_left _ _ _ _ (by omega),path_end b hb]
    by_cases hh:s≤i∧i≤finish s c
    · rw [show i=finish s c by omega,path2_right _ _ _ _ hs (by unfold finish;omega) (le_refl _)]
      unfold finish
      rw [show s+3*c-1-s=3*c-1 by omega,path_end c hc]
      omega
    · exact path2_other _ _ _ _ (by omega) (by omega)
  have hj:path2 b c s (i+1)=i+1:=by
    by_cases h:s≤i+1∧i+1≤finish s c
    · rw [show i+1=s by omega,path2_right _ _ _ _ hs (le_refl _) (by unfold finish;omega),
        Nat.sub_self,path_start,Nat.add_zero]
    · exact path2_other _ _ _ _ (by omega) (by omega)
  rw [hi,hj]
  refine Or.inl ⟨rfl,fun h=>by have :=unit_bound b _ hb h;omega,?_⟩
  intro h
  have h1: s≤i := (moved_mem.mp h).1
  have h2:=unit_bound c (i-s) hc (moved_mem.mp h).2
  unfold finish at hr
  omega
#print axioms path2_bounds
#print axioms path2_inj
#print axioms good2_edge
end IndependentPlaced
