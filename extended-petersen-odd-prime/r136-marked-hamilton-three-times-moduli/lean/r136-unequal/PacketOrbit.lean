/- SPDX-License-Identifier: MIT -/
import PacketPlaced
import PacketSnakeWalk
import ThreeRectangleKeying
import CompositeThreeRowFirst
namespace PacketOrbit
open Finset PacketPath PacketSnake PacketCuts PacketPlaced EPGOrbit CompositePairCycles
abbrev V (k:ℕ) := ZMod (4*k+1)

def castStarts (k:ℕ) (S:Finset ℕ) := S.image (fun x:ℕ=>(x:V k))

theorem cast_mem_iff (k:ℕ) (S:Finset ℕ) (hS:∀a∈S,a < 4*k+1) (x:ℕ) (hx:x < 4*k+1) :
    (x:V k)∈castStarts k S ↔ x∈S := by
  constructor
  · rintro hh
    obtain ⟨y,hy,he⟩:=mem_image.mp hh
    have hh:=congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hS y hy),ZMod.val_natCast_of_lt hx] at hh
    exact hh ▸ hy
  · intro h
    exact mem_image.mpr ⟨x,h,rfl⟩

theorem cast_moved_iff (k t:ℕ) (S:Finset ℕ) (x:V k) :
    x+(t:V k)∈castStarts k (moved t S) ↔ x∈castStarts k S := by
  simp only [castStarts,moved,image_image,mem_image,Function.comp_apply,Nat.cast_add]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha,by apply add_right_cancel (b:=(t:V k));simpa [add_comm] using he⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,add_comm _ _⟩

def green (k b c:ℕ) (z:V k):V k := path2 b c z.val
def snake (k d q:ℕ) (z:V k):V k := index d q z.val

theorem green_bijective (k b c:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hfin:finish b c < 4*k+1) : Function.Bijective (green k b c) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have hh:=congrArg ZMod.val he
  change ((path2 b c x.val:ℕ):V k).val=((path2 b c y.val:ℕ):V k).val at hh
  rw [ZMod.val_natCast_of_lt (path2_bounds b c _ _ hb hc hbo hco hfin x.val_lt),
      ZMod.val_natCast_of_lt (path2_bounds b c _ _ hb hc hbo hco hfin y.val_lt)] at hh
  exact ZMod.val_injective _ (path2_inj b c _ _ hb hc hbo hco hh)

theorem snake_bijective (k d q:ℕ) (hd:0 < d) (hq:3 ≤ q) (hn:4*k+1=d*q) :
    Function.Bijective (snake k d q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  have hh:=congrArg ZMod.val he
  change ((index d q x.val:ℕ):V k).val=((index d q y.val:ℕ):V k).val at hh
  have hx := index_bound d q x.val hd hq (hn ▸ x.val_lt)
  have hy := index_bound d q y.val hd hq (hn ▸ y.val_lt)
  have hxn:index d q x.val<4*k+1:=by omega
  have hyn:index d q y.val<4*k+1:=by omega
  rw [ZMod.val_natCast_of_lt hxn,ZMod.val_natCast_of_lt hyn] at hh
  exact ZMod.val_injective _ (index_inj d q _ _ hd hq (hn ▸ x.val_lt) (hn ▸ y.val_lt) hh)

def GreenClass (k b c:ℕ) (e:Sym2 (V k)):Prop :=
  (∃ x:V k, x∉castStarts k (leftUnit b) ∧ x∉castStarts k (rightUnit b c) ∧ e=orbitEdge 1 x) ∨
  (∃ x:V k, x∈castStarts k (leftVert b) ∧ e=orbitEdge (b:V k) x) ∨
  (∃ x:V k, x∈castStarts k (rightVert b c) ∧ e=orbitEdge (c:V k) x)

theorem green_good (k b c:ℕ) (hb:3 ≤ b) (hc:3 ≤ c) (hbo:b%2=1) (hco:c%2=1)
    (hfin:finish b c < 4*k+1) (z:V k) :
    GreenClass k b c s(green k b c z,green k b c (z+1)) := by
  have hl : ∀ x∈leftUnit b,x < 4*k+1:=by
    intro x hx
    have :=unit_bound b x hb hx
    unfold finish shift at hfin
    omega
  have hr:∀x∈rightUnit b c,x < 4*k+1:=by
    intro x hx
    obtain ⟨h1,h2⟩:=moved_mem.mp hx
    have :=unit_bound c _ hc h2
    unfold finish at hfin
    omega
  unfold green
  rw [CompositeSnakeCover.next_val]
  by_cases hlast:z.val+1=4*k+1
  · rw [if_pos hlast]
    have h0:path2 b c 0=0:=by rw [path2_left _ _ _ (by omega),path_start]
    have hz:path2 b c z.val=z.val:=by
      by_cases h:z.val ≤ finish b c
      · have he:z.val=finish b c:=by omega
        rw [he,path2_end b c hb hc]
      · unfold path2
        rw [if_neg (by unfold finish at h;omega),if_neg h]
    rw [h0,hz]
    left
    refine ⟨z.val,?_,?_,?_⟩
    · rw [cast_mem_iff k _ hl z.val z.val_lt]
      intro h
      have :=unit_bound b _ hb h
      unfold finish shift at hfin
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
    have hx:=path2_bounds b c _ _ hb hc hbo hco hfin z.val_lt
    have hy:=path2_bounds b c _ _ hb hc hbo hco hfin hnext
    rcases good2_edge b c z.val hb hc hbo hco with h|h|h|h|h|h
    · exact Or.inl ⟨_,fun hh=>h.2.1 ((cast_mem_iff k _ hl _ hx).mp hh),
        fun hh=>h.2.2 ((cast_mem_iff k _ hr _ hx).mp hh),CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩
    · exact Or.inl ⟨_,fun hh=>h.2.1 ((cast_mem_iff k _ hl _ hy).mp hh),
        fun hh=>h.2.2 ((cast_mem_iff k _ hr _ hy).mp hh),CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩
    · exact Or.inr (Or.inl ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
    · exact Or.inr (Or.inl ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)
    · exact Or.inr (Or.inr ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_forward h.1⟩)
    · exact Or.inr (Or.inr ⟨_,mem_image.mpr ⟨_,h.2,rfl⟩,CompositeThreeRowFirst.orbitEdge_nat_backward h.1⟩)

#print axioms green_bijective
#print axioms snake_bijective
#print axioms green_good
end PacketOrbit
