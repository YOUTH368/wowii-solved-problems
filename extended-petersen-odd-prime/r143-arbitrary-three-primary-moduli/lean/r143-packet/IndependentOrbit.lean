/- SPDX-License-Identifier: MIT -/
import IndependentPlaced
import PacketAssembly
namespace IndependentOrbit
open Finset PacketPath PacketCuts EPGOrbit CompositePairCycles
open IndependentPlaced
open PacketOrbit (castStarts cast_mem_iff)
open PacketPlaced (moved moved_mem)
abbrev V (k:ℕ) := ZMod (4*k+1)
def green (k b c s:ℕ) (z:V k):V k := path2 b c s z.val
theorem green_bijective (k b c s:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hs : 3*b ≤ s) (hfin:finish s c < 4*k+1) : Function.Bijective (green k b c s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have hh:=congrArg ZMod.val he
  change ((path2 b c s x.val:ℕ):V k).val=((path2 b c s y.val:ℕ):V k).val at hh
  rw [ZMod.val_natCast_of_lt (path2_bounds b c s _ _ hb hc hbo hco hs hfin x.val_lt),
      ZMod.val_natCast_of_lt (path2_bounds b c s _ _ hb hc hbo hco hs hfin y.val_lt)] at hh
  exact ZMod.val_injective _ (path2_inj b c s _ _ hb hc hbo hco hs hh)

def GreenClass (k b c s:ℕ) (e:Sym2 (V k)):Prop :=
  (∃ x:V k, x∉castStarts k (unitStarts b) ∧ x∉castStarts k (rightUnit s c) ∧ e=orbitEdge 1 x) ∨
  (∃ x:V k, x∈castStarts k (vertStarts b) ∧ e=orbitEdge (b:V k) x) ∨
  (∃ x:V k, x∈castStarts k (rightVert s c) ∧ e=orbitEdge (c:V k) x)

theorem green_good (k b c s:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hs : 3*b ≤ s) (hfin:finish s c < 4*k+1) (z:V k) :
    GreenClass k b c s s(green k b c s z,green k b c s (z+1)) := by
  have hl : ∀ x∈unitStarts b,x < 4*k+1:=by
    intro x hx
    have :=unit_bound b x hb hx
    unfold finish at hfin
    omega
  have hr:∀x∈rightUnit s c,x < 4*k+1:=by
    intro x hx
    obtain ⟨h1,h2⟩:=moved_mem.mp hx
    have :=unit_bound c _ hc h2
    unfold finish at hfin
    omega
  unfold green
  rw [CompositeSnakeCover.next_val]
  by_cases hlast:z.val+1=4*k+1
  · rw [if_pos hlast]
    have h0:path2 b c s 0=0:=by rw [path2_left _ _ _ _ (by omega),path_start]
    have hz:path2 b c s z.val=z.val:=by
      have hh: finish s c ≤ z.val:=by omega
      by_cases h:z.val=finish s c
      · rw [h,path2_right _ _ _ _ hs (by unfold finish;omega) (le_refl _)]
        unfold finish
        rw [show s+3*c-1-s=3*c-1 by omega,path_end c hc]
        omega
      · exact path2_other _ _ _ _ (by unfold finish at hh;omega) (by omega)
    rw [h0,hz]
    left
    refine ⟨z.val,?_,?_,?_⟩
    · rw [cast_mem_iff k _ hl z.val z.val_lt]
      intro h
      have :=unit_bound b _ hb h
      unfold finish at hfin
      omega
    · rw [cast_mem_iff k _ hr z.val z.val_lt]
      intro h
      have :=unit_bound c _ hc (moved_mem.mp h).2
      unfold finish at hfin
      omega
    · rw [orbitEdge]
      have h:(z.val:V k)+1=0:=by
        calc
          _=((z.val+1:ℕ):V k):=by push_cast;rfl
          _=0:=by rw [hlast];exact ZMod.natCast_self _
      rw [h,Nat.cast_zero]
  · rw [if_neg hlast]
    have hnext:z.val+1 < 4*k+1:=by have:=z.val_lt;omega
    have hx:=path2_bounds b c s _ _ hb hc hbo hco hs hfin z.val_lt
    have hy:=path2_bounds b c s _ _ hb hc hbo hco hs hfin hnext
    rcases good2_edge b c s z.val hb hc hbo hco hs with h|h|h|h|h|h
    · exact Or.inl ⟨_,fun hh=>h.2.1 ((cast_mem_iff k _ hl _ hx).mp hh),
        fun hh=>h.2.2 ((cast_mem_iff k _ hr _ hx).mp hh),CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩
    · exact Or.inl ⟨_,fun hh=>h.2.1 ((cast_mem_iff k _ hl _ hy).mp hh),
        fun hh=>h.2.2 ((cast_mem_iff k _ hr _ hy).mp hh),CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩
    · exact Or.inr (Or.inl ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
    · exact Or.inr (Or.inl ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)
    · exact Or.inr (Or.inr ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
    · exact Or.inr (Or.inr ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)


#print axioms green_bijective
#print axioms green_good
end IndependentOrbit
