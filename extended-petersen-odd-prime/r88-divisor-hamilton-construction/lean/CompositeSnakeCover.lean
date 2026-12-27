/- SPDX-License-Identifier: MIT -/
import CompositeUnitNormalize

namespace CompositeSnakeCover
open Finset EPGOrbit EPGGeneral CompositeUnitNormalize CompositePairCycles
abbrev V (k : ℕ) := ZMod (4*k+1)

def snakeCase (A T N x y : ℕ) : Prop :=
  (∃ z<T, (x=z ∧ y=z+A) ∨ (y=z ∧ x=z+A)) ∨
  (∃ z<A, z%2=1 ∧ x=z ∧ y=z+1) ∨
  (∃ z<A, z%2=0 ∧ x=T+z ∧ y=(T+z+1)%N)

def otherCase (A T x y : ℕ) : Prop :=
  (∃ z<A, (x=z ∧ y=T+z) ∨ (y=z ∧ x=T+z)) ∨
  (∃ z<A, z%2=0 ∧ x=z ∧ y=z+1) ∨
  (∃ z<A, z%2=1 ∧ x=T+z ∧ y=T+z+1) ∨
  (∃ z, A≤z ∧ z<T ∧ x=z ∧ y=z+1)

/-- A symmetric, modulus-free description of the snake's edges. -/
def snakeFlat (A T N x y : ℕ) : Prop :=
  (∃ z<T, (x=z ∧ y=z+A) ∨ (y=z ∧ x=z+A)) ∨
  (∃ z<A, z%2=1 ∧ x=z ∧ y=z+1) ∨
  (∃ z<A, z%2=0 ∧ x=T+z ∧ y=T+z+1) ∨
  (x+1=N ∧ y=0)

theorem snake_flat {A T N x y : ℕ} (hN : N=T+A)
    (hs : snakeCase A T N x y) : snakeFlat A T N x y := by
  unfold snakeCase at hs
  rcases hs with h | h | ⟨z,hz,he,hx,hy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hlt : T+z+1<N
    · exact Or.inr (Or.inr (Or.inl ⟨z,hz,he,hx,by simpa [Nat.mod_eq_of_lt hlt] using hy⟩))
    · have heq : T+z+1=N := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by simpa [heq] using hy⟩))

/-- Natural edges of the two cycles cannot coincide, even after reversal. -/
theorem class_disjoint {A T N x y : ℕ} (hA : 3≤A) (hT : 2*A≤T)
    (hN : N=T+A) (hx : x<N) (hy : y<N)
    (hs : snakeCase A T N x y) :
    ¬ (otherCase A T x y ∨ otherCase A T y x) := by
  have hsf := snake_flat hN hs
  unfold snakeFlat at hsf
  rintro (ho | ho)
  all_goals unfold otherCase at ho
  all_goals
    rcases hsf with ⟨z,hz,(⟨h₁,h₂⟩|⟨h₁,h₂⟩)⟩ |
      ⟨z,hz,hpar,h₁,h₂⟩ | ⟨z,hz,hpar,h₁,h₂⟩ | ⟨h₁,h₂⟩
    <;> rcases ho with ⟨w,hw,(⟨h₃,h₄⟩|⟨h₃,h₄⟩)⟩ |
      ⟨w,hw,hpar',h₃,h₄⟩ | ⟨w,hw,hpar',h₃,h₄⟩ | ⟨w,hw₁,hw₂,h₃,h₄⟩
    <;> omega

theorem edge_pair_of_add {k x y d A : ℕ} (hxy : y=x+d)
    (hd : d=A ∨ d=1) :
    s((x:V k),(y:V k))∈edgeCover {(A:V k),1} := by
  rw [edgeCover_mem_iff]
  left
  rw [hxy,Nat.cast_add,add_sub_cancel_left]
  rcases hd with rfl | rfl <;> simp

theorem edge_pair_of_add_rev {k x y d A : ℕ} (hxy : x=y+d)
    (hd : d=A ∨ d=1) :
    s((x:V k),(y:V k))∈edgeCover {(A:V k),1} := by
  rw [edgeCover_mem_iff]
  right
  rw [hxy,Nat.cast_add,add_sub_cancel_left]
  rcases hd with rfl | rfl <;> simp

theorem snake_edge_mem {k A T x y : ℕ} (hN : 4*k+1=T+A)
    (hs : snakeCase A T (4*k+1) x y) :
    s((x:V k),(y:V k))∈edgeCover {(A:V k),1} := by
  have hsf := snake_flat hN hs
  unfold snakeFlat at hsf
  rcases hsf with ⟨z,hz,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ |
    ⟨z,hz,hp,rfl,rfl⟩ | ⟨z,hz,hp,rfl,rfl⟩ | ⟨heq,rfl⟩
  · exact edge_pair_of_add rfl (Or.inl rfl)
  · exact edge_pair_of_add_rev rfl (Or.inl rfl)
  · exact edge_pair_of_add rfl (Or.inr rfl)
  · exact edge_pair_of_add rfl (Or.inr rfl)
  · rw [edgeCover_mem_iff]
    left
    have he : (x:V k)+1=0 := by
      calc
        (x:V k)+1 = ((x+1:ℕ):V k) := by push_cast; rfl
        _ = 0 := by rw [heq]; exact ZMod.natCast_self (4*k+1)
    have he' : (0:V k)-(x:V k)=1 := by linear_combination -he
    simp [he']

theorem other_edge_mem {k A T x y : ℕ} (hN : 4*k+1=T+A)
    (ho : otherCase A T x y) :
    s((x:V k),(y:V k))∈edgeCover {(A:V k),1} := by
  have he : (T:V k)+(A:V k)=0 := by
    calc
      (T:V k)+(A:V k)=((T+A:ℕ):V k) := by push_cast; rfl
      _=0 := by rw [←hN]; exact ZMod.natCast_self _
  unfold otherCase at ho
  rcases ho with ⟨z,hz,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ |
    ⟨z,hz,hp,rfl,rfl⟩ | ⟨z,hz,hp,rfl,rfl⟩ | ⟨z,hz,ht,rfl,rfl⟩
  · rw [edgeCover_mem_iff]
    right
    simp only [mem_insert,mem_singleton,Nat.cast_add]
    left
    linear_combination -he
  · rw [edgeCover_mem_iff]
    left
    simp only [mem_insert,mem_singleton,Nat.cast_add]
    left
    linear_combination -he
  · exact edge_pair_of_add rfl (Or.inr rfl)
  · exact edge_pair_of_add rfl (Or.inr rfl)
  · exact edge_pair_of_add rfl (Or.inr rfl)

theorem next_val {k : ℕ} (z : V k) :
    (z+1).val=if z.val+1=4*k+1 then 0 else z.val+1 := by
  have hz := z.val_lt
  have he : z+1=((z.val+1:ℕ):V k) := by simp
  rw [he]
  split
  · rename_i hh
    rw [hh,ZMod.natCast_self,ZMod.val_zero]
  · apply ZMod.val_natCast_of_lt
    omega

theorem natural_cover_pair (k A T : ℕ) (hA : 3≤A) (hT : 2*A≤T)
    (hN : 4*k+1=T+A) (c d : ℕ→ℕ)
    (hcB : ∀ i<4*k+1, c i<4*k+1) (hdB : ∀ i<4*k+1, d i<4*k+1)
    (hc : Function.Bijective (fun z : V k => (c z.val:V k)))
    (hd : Function.Bijective (fun z : V k => (d z.val:V k)))
    (hs : ∀ i<4*k+1, snakeCase A T (4*k+1) (c i)
       (c (if i+1=4*k+1 then 0 else i+1)))
    (ho : ∀ i<4*k+1, otherCase A T (d i)
       (d (if i+1=4*k+1 then 0 else i+1))) :
    PairDecomp k (A:V k) 1 := by
  classical
  let C := fun z : V k => (c z.val:V k)
  let D := fun z : V k => (d z.val:V k)
  have hS : ∀ z : V k, snakeCase A T (4*k+1) (c z.val) (c (z+1).val) := by
    intro z
    rw [next_val]
    exact hs z.val z.val_lt
  have hO : ∀ z : V k, otherCase A T (d z.val) (d (z+1).val) := by
    intro z
    rw [next_val]
    exact ho z.val z.val_lt
  have hdis : Disjoint (cyclicOrderCover C) (cyclicOrderCover D) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    have hEq : s(C i,C (i+1))=s(D j,D (j+1)) := hi.trans hj.symm
    rw [Sym2.eq_iff] at hEq
    have cast_inj : ∀ {x y : ℕ}, x<4*k+1 → y<4*k+1 → (x:V k)=(y:V k) → x=y := by
      intro x y hx hy he
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using hv
    rcases hEq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have e1 := cast_inj (hcB _ i.val_lt) (hdB _ j.val_lt) h1
      have e2 := cast_inj (hcB _ (i+1).val_lt) (hdB _ (j+1).val_lt) h2
      exact class_disjoint hA hT hN (hcB _ i.val_lt) (hcB _ (i+1).val_lt) (hS i)
        (Or.inl (by rw [e1,e2]; exact hO j))
    · have e1 := cast_inj (hcB _ i.val_lt) (hdB _ (j+1).val_lt) h1
      have e2 := cast_inj (hcB _ (i+1).val_lt) (hdB _ j.val_lt) h2
      exact class_disjoint hA hT hN (hcB _ i.val_lt) (hcB _ (i+1).val_lt) (hS i)
        (Or.inr (by rw [e1,e2]; exact hO j))
  have hsub : cyclicOrderCover C ∪ cyclicOrderCover D ⊆ edgeCover {(A:V k),1} := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact snake_edge_mem hN (hS i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact other_edge_mem hN (hO i)
  have hk : 0<k := by omega
  have haVal : (A:V k).val=A := ZMod.val_natCast_of_lt (by omega)
  have h1Val : (1:V k).val=1 := by
    change ((1:ℕ):V k).val=1
    exact ZMod.val_natCast_of_lt (by omega)
  have hne : (A:V k)≠1 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [haVal,h1Val] at hv
    omega
  have hpos : ({(A:V k),1} : Finset (V k)) ⊆ positiveLengths (4*k+1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · apply (mem_positiveLengths_iff _).mpr
      rw [haVal]
      omega
    · obtain rfl := mem_singleton.mp hx
      apply (mem_positiveLengths_iff _).mpr
      rw [h1Val]
      omega
  have hno : NoOpposite ({(A:V k),1} : Finset (V k)) := by
    intro x hx hn
    exact (positiveLengths_noOpposite x (hpos hx)) (hpos hn)
  refine ⟨C,D,hc,hd,hdis,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [card_edgeCover _ hno,card_union_of_disjoint hdis,cyclic_cover_card hk C hc,
    cyclic_cover_card hk D hd,card_insert_of_notMem (by simpa using hne),card_singleton,ZMod.card]
  omega

#print axioms snake_flat
#print axioms class_disjoint
#print axioms edge_pair_of_add
#print axioms edge_pair_of_add_rev
#print axioms snake_edge_mem
#print axioms other_edge_mem
#print axioms next_val
#print axioms natural_cover_pair

end CompositeSnakeCover
