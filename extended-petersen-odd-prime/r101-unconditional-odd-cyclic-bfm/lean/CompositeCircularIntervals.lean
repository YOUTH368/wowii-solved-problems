/- SPDX-License-Identifier: MIT -/
import CompositeFixedIntervals
import Mathlib.Data.Nat.ModEq

namespace CompositeCircularIntervals
open Finset

noncomputable def gap (m : ℕ) (F : Finset ℕ) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ (j+d)%m∈F then Nat.find h else 0

theorem gap_spec (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) (hj : j∈F) :
    0 < gap m F j ∧ gap m F j ≤ m ∧ (j+gap m F j)%m∈F := by
  classical
  have hjm := mem_range.mp (hF hj)
  have h : ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ (j+d)%m∈F := by
    refine ⟨m,hm,le_rfl,?_⟩
    simpa [Nat.add_mod_right,Nat.mod_eq_of_lt hjm] using hj
  unfold gap
  rw [dif_pos h]
  exact Nat.find_spec h

theorem gap_min (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) (hj : j∈F) (t : ℕ) (ht : 0 < t) (hu : t < gap m F j) :
    (j+t)%m∉F := by
  classical
  have hsp := gap_spec m F hF hm j hj
  intro he
  have h : ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ (j+d)%m∈F :=
    ⟨t,ht,by omega,he⟩
  have htM : t ≤ m := by omega
  unfold gap at hu
  rw [dif_pos h] at hu
  have hle := Nat.find_min' h (show 0 < t ∧ t ≤ m ∧ (j+t)%m∈F from ⟨ht,htM,he⟩)
  omega

noncomputable def columns (m : ℕ) (F : Finset ℕ) (j : ℕ) : List ℕ :=
  if j∈F then (List.range (gap m F j)).map (fun t=>(j+t)%m) else []

theorem columns_mem (m : ℕ) (F : Finset ℕ) (j c : ℕ) :
    c∈columns m F j ↔ j∈F ∧ ∃ t < gap m F j,c=(j+t)%m := by
  unfold columns
  by_cases hj : j∈F <;> simp [hj,eq_comm]

theorem columns_bound (m : ℕ) (F : Finset ℕ) (hm : 0 < m) (j c : ℕ)
    (hc : c∈columns m F j) : j∈F ∧ c < m := by
  obtain ⟨hj,t,ht,rfl⟩ := (columns_mem m F j c).mp hc
  exact ⟨hj,Nat.mod_lt _ hm⟩

theorem columns_nodup (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) : (columns m F j).Nodup := by
  unfold columns
  split
  · rename_i hj
    have hsp := gap_spec m F hF hm j hj
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb he
    have ham := List.mem_range.mp ha
    have hbm := List.mem_range.mp hb
    have hmode : j+a ≡ j+b [MOD m] := he
    have heq : a ≡ b [MOD m] := Nat.ModEq.add_left_cancel' j hmode
    change a%m=b%m at heq
    simpa [Nat.mod_eq_of_lt (by omega : a < m),Nat.mod_eq_of_lt (by omega : b < m)] using heq
  · simp

theorem columns_head (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) (hj : j∈F) : (columns m F j).head?=some j := by
  have hsp := gap_spec m F hF hm j hj
  have hjm := mem_range.mp (hF hj)
  unfold columns
  rw [if_pos hj,List.head?_map]
  have he : gap m F j=(gap m F j-1)+1 := by omega
  rw [he,List.range_succ_eq_map]
  simp [Nat.mod_eq_of_lt hjm]

theorem columns_last (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) (hj : j∈F) :
    ∃ t,(columns m F j).getLast?=some t ∧ (t+1)%m∈F := by
  have hsp := gap_spec m F hF hm j hj
  refine ⟨(j+(gap m F j-1))%m,?_,?_⟩
  · unfold columns
    rw [if_pos hj,List.getLast?_map]
    have he : gap m F j=(gap m F j-1)+1 := by omega
    conv_lhs => rw [he]
    rw [List.range_succ,List.getLast?_append]
    simp
  · have he : ((j+(gap m F j-1))%m+1)%m=(j+gap m F j)%m := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [he]
    exact hsp.2.2

def colStep (m : ℕ) (F : Finset ℕ) (u v : ℕ) : Prop :=
  v=(u+1)%m ∧ v∉F

theorem columns_chain (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j : ℕ) : (columns m F j).IsChain (colStep m F) := by
  unfold columns
  split
  · rename_i hj
    rw [List.isChain_map,List.isChain_range]
    intro t ht
    refine ⟨?_,gap_min m F hF hm j hj (t+1) (by omega) (by omega)⟩
    rw [Nat.mod_add_mod]
    congr 1
  · simp

/-- Disjoint circular intervals for distinct origins, using cancellation
of common offsets mod m and the least-next-origin condition. -/
theorem columns_disjoint (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (j l : ℕ) (hne : j ≠ l) : List.Disjoint (columns m F j) (columns m F l) := by
  intro c hc hd
  obtain ⟨hj,a,ha,he⟩ := (columns_mem m F j c).mp hc
  obtain ⟨hl,b,hb,hg⟩ := (columns_mem m F l c).mp hd
  have hjm := mem_range.mp (hF hj)
  have hlm := mem_range.mp (hF hl)
  have hmod : j+a ≡ l+b [MOD m] := he.symm.trans hg
  rcases lt_trichotomy a b with hab|hab|hab
  · have h1 : l+(b-a) ≡ j [MOD m] := by
      have hh : l+(b-a)+a ≡ j+a [MOD m] := by simpa [show l+(b-a)+a=l+b by omega] using hmod.symm
      exact Nat.ModEq.add_right_cancel' a hh
    have h1' : (l+(b-a))%m=j := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hjm] using h1
    exact gap_min m F hF hm l hl (b-a) (by omega) (by omega) (h1' ▸ hj)
  · subst b
    have h1 : j ≡ l [MOD m] := Nat.ModEq.add_right_cancel' a hmod
    exact hne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hjm,Nat.mod_eq_of_lt hlm] using h1)
  · have h1 : j+(a-b) ≡ l [MOD m] := by
      have hh : j+(a-b)+b ≡ l+b [MOD m] := by simpa [show j+(a-b)+b=j+a by omega] using hmod
      exact Nat.ModEq.add_right_cancel' b hh
    have h1' : (j+(a-b))%m=l := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hlm] using h1
    exact gap_min m F hF hm j hj (a-b) (by omega) (by omega) (h1' ▸ hl)

/-- For every valid column, choose a nearest preceding origin. Its
clockwise interval contains that column. -/
theorem columns_cover (m : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (hne : F.Nonempty) (c : ℕ) (hc : c < m) : ∃ j∈F,c∈columns m F j := by
  classical
  obtain ⟨j,hj⟩ := hne
  have hjm := mem_range.mp (hF hj)
  have h0 : ∃ t : ℕ, ∃ j∈F,t < m ∧ (j+t)%m=c := by
    by_cases h : j ≤ c
    · refine ⟨c-j,j,hj,by omega,?_⟩
      rw [show j+(c-j)=c by omega,Nat.mod_eq_of_lt hc]
    · refine ⟨c+m-j,j,hj,by omega,?_⟩
      rw [show j+(c+m-j)=c+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hc]
  let t := Nat.find h0
  obtain ⟨l,hl,ht,he⟩ := Nat.find_spec h0
  change t < m at ht
  change (l+t)%m=c at he
  refine ⟨l,hl,(columns_mem m F l c).mpr ⟨hl,t,?_,he.symm⟩⟩
  by_contra! hge
  have hsp := gap_spec m F hF hm l hl
  let u := gap m F l
  let l' := (l+u)%m
  have hlf : l'∈F := hsp.2.2
  have hu : 0 < u := hsp.1
  have hule : u ≤ t := hge
  have he' : (l'+(t-u))%m=c := by
    dsimp [l']
    rw [Nat.mod_add_mod,show l+u+(t-u)=l+t by omega,he]
  have hmin := Nat.find_min' h0 (show ∃ j∈F,t-u < m ∧ (j+(t-u))%m=c from ⟨l',hlf,by omega,he'⟩)
  change t ≤ t-u at hmin
  omega

#print axioms gap_spec
#print axioms gap_min
#print axioms columns_mem
#print axioms columns_bound
#print axioms columns_nodup
#print axioms columns_head
#print axioms columns_last
#print axioms columns_chain
#print axioms columns_disjoint
#print axioms columns_cover
end CompositeCircularIntervals
