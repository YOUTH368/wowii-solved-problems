/- SPDX-License-Identifier: MIT -/
import CompositeCircularSnake
import CompositeCycleExpansion

namespace CompositeGenericSeamSplice
open Finset CompositeCircularIntervals CompositeCircularSnake CompositeFixedIntervals CompositeCycleExpansion
variable {X : Type*}
abbrev V (X : Type*) := X ⊕ (ℕ×ℕ)

def Good (m R : ℕ) : V X→Prop
  | .inl _ => True
  | .inr (r,j) => r < R ∧ j < m

/-- Old non-seam edges keep their own tags. Only seam edges are replaced
by snakes, selected using explicit occurrence tags even for parallel
base edges. -/
def forward (m R : ℕ) (F : Finset ℕ) (start finish : ℕ→X)
    (oldEdge : X→X→Prop) : V X→V X→Prop
  | .inl x,.inl y => oldEdge x y
  | .inl x,.inr (r,j) => r=0 ∧ x=start j ∧ j∈F
  | .inr (r,j),.inl x => r+1=R ∧ x=finish j ∧ j∈F
  | .inr p,.inr q => stepClass m F p q

def LiftClass (m R : ℕ) (F : Finset ℕ) (start finish : ℕ→X)
    (oldEdge : X→X→Prop) (x y : V X) : Prop :=
  forward m R F start finish oldEdge x y ∨ forward m R F start finish oldEdge y x

theorem lift_symm {m R : ℕ} {F : Finset ℕ} {start finish : ℕ→X}
    {oldEdge : X→X→Prop} {x y : V X}
    (h : LiftClass m R F start finish oldEdge x y) : LiftClass m R F start finish oldEdge y x := h.symm

noncomputable def interior (m R : ℕ) (F : Finset ℕ) (seam : X→Option (ℕ×Bool))
    (x : X) : List (ℕ×ℕ) :=
  match seam x with
  | none => []
  | some (j,b) => if b then (snake R (columns m F j)).reverse else snake R (columns m F j)

theorem interior_nodup (m R : ℕ) (F : Finset ℕ) (hF : F⊆range m) (hm : 0 < m)
    (seam : X→Option (ℕ×Bool)) (x : X) : (interior m R F seam x).Nodup := by
  unfold interior
  split
  · simp
  · rename_i j b he
    split
    · exact List.nodup_reverse.mpr (snake_nodup R _ (columns_nodup m F hF hm j))
    · exact snake_nodup R _ (columns_nodup m F hF hm j)

theorem interior_mem (m R : ℕ) (F : Finset ℕ) (seam : X→Option (ℕ×Bool))
    (x : X) (r c : ℕ) :
    (r,c)∈interior m R F seam x ↔
      ∃ j b,seam x=some (j,b) ∧ r < R ∧ c∈columns m F j := by
  unfold interior
  cases he : seam x with
  | none => simp
  | some p =>
    rcases p with ⟨j,b⟩
    cases b <;> simp [snake_mem]

theorem lift_forward_path (m R j : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hm : 0 < m) (hR : R%2=0) (hR0 : 0 < R) (hj : j∈F)
    (start finish : ℕ→X) (oldEdge : X→X→Prop) :
    ((Sum.inl (start j) :: (snake R (columns m F j)).map Sum.inr) ++ [Sum.inl (finish j)]).IsChain
       (LiftClass m R F start finish oldEdge) := by
  have hr : R-1+1=R := by omega
  obtain ⟨hhead,hlast⟩ := circular_snake_endpoints m (R-1) F hF hm (by omega) j hj
  rw [hr] at hhead hlast
  have hmid := circular_snake_chain m R F hF hm j hj
  have hmap : ((snake R (columns m F j)).map (Sum.inr : ℕ×ℕ→V X)).IsChain
      (LiftClass m R F start finish oldEdge) := by
    rw [List.isChain_map]
    exact hmid.imp (fun {_ _} h=>Or.inl h)
  rw [List.cons_append,List.isChain_cons]
  constructor
  · intro y hy
    rw [List.head?_append,List.head?_map,hhead] at hy
    change some (Sum.inr (0,j):V X)=some y at hy
    cases hy
    exact Or.inl ⟨rfl,rfl,hj⟩
  · apply List.IsChain.append hmap (by simp)
    intro x hx y hy
    rw [List.getLast?_map,hlast] at hx
    simp only [Option.map_some,Option.mem_def,Option.some.injEq,List.head?_singleton] at hx hy
    subst x; subst y
    exact Or.inl ⟨hr,rfl,hj⟩

theorem lift_backward_path (m R j : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hm : 0 < m) (hR : R%2=0) (hR0 : 0 < R) (hj : j∈F)
    (start finish : ℕ→X) (oldEdge : X→X→Prop) :
    ((Sum.inl (finish j) :: (snake R (columns m F j)).reverse.map Sum.inr) ++ [Sum.inl (start j)]).IsChain
       (LiftClass m R F start finish oldEdge) := by
  have h := lift_forward_path m R j F hF hm hR hR0 hj start finish oldEdge
  have hrev := List.isChain_reverse.mpr
    (h.imp (fun {_ _} he=>lift_symm he) :
      ((Sum.inl (start j) :: (snake R (columns m F j)).map Sum.inr) ++ [Sum.inl (finish j)]).IsChain
        (fun x y=>LiftClass m R F start finish oldEdge y x))
  simpa [List.reverse_append,List.reverse_cons,List.map_reverse] using hrev

theorem seam_block_chain (m R : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hm : 0 < m) (hR : R%2=0) (hR0 : 0 < R)
    (start finish : ℕ→X) (oldEdge : X→X→Prop) (σ : X→X)
    (seam : X→Option (ℕ×Bool))
    (hseam : ∀ x j b,seam x=some (j,b) → j∈F ∧
      (if b then x=finish j ∧ σ x=start j else x=start j ∧ σ x=finish j))
    (hold : ∀ x,seam x=none → oldEdge x (σ x) ∨ oldEdge (σ x) x)
    (x : X) :
    (block (interior m R F seam) x ++ [Sum.inl (σ x)]).IsChain
      (LiftClass m R F start finish oldEdge) := by
  cases he : seam x with
  | none =>
    simp only [block,interior,he,List.map_nil,List.cons_append,List.nil_append,List.isChain_cons_cons,
      List.isChain_singleton,and_true]
    exact hold x he
  | some p =>
    rcases p with ⟨j,b⟩
    have h := hseam x j b he
    cases b
    · change j∈F ∧ x=start j ∧ σ x=finish j at h
      have hpath : interior m R F seam x=snake R (columns m F j) := by simp [interior,he]
      rw [block,hpath,h.2.2,h.2.1]
      exact lift_forward_path m R j F hF hm hR hR0 h.1 start finish oldEdge
    · change j∈F ∧ x=finish j ∧ σ x=start j at h
      have hpath : interior m R F seam x=(snake R (columns m F j)).reverse := by simp [interior,he]
      rw [block,hpath,h.2.2,h.2.1]
      exact lift_backward_path m R j F hF hm hR hR0 h.1 start finish oldEdge

/-- General seam expansion. The seam origin labels are the real edge
tags, not inferred from endpoints, so the statement handles a colored
parallel base. The expanded list spans every old vertex and every
inserted coordinate exactly once, with an exact chain of edge classes. -/
theorem splice_cycle (m R : ℕ) (F : Finset ℕ) (hF : F⊆range m)
    (hne : F.Nonempty) (hm : 0 < m) (hR : R%2=0) (hR0 : 0 < R)
    (start finish : ℕ→X) (oldEdge : X→X→Prop) (σ : X→X)
    (seam : X→Option (ℕ×Bool))
    (hseam : ∀ x j b,seam x=some (j,b) → j∈F ∧
      (if b then x=finish j ∧ σ x=start j else x=start j ∧ σ x=finish j))
    (hold : ∀ x,seam x=none → oldEdge x (σ x) ∨ oldEdge (σ x) x)
    (hinj : ∀ x y j b c,seam x=some (j,b) → seam y=some (j,c) → x=y)
    (hcover : ∀ j∈F,∃ x b,seam x=some (j,b))
    (L : List X) (a : X) (hN : L.Nodup) (hS : ∀ x,x∈L)
    (hH : L.head?=some a) (hC : (L++[a]).IsChain (fun x y=>σ x=y)) :
    ∃ W : List (V X), W.Nodup ∧ (∀ x,x∈W ↔ Good m R x) ∧
      W.head?=some (Sum.inl a) ∧ (W++[Sum.inl a]).IsChain
        (LiftClass m R F start finish oldEdge) := by
  let f := interior m R F seam
  have hD : ∀ x y,x ≠ y → List.Disjoint (f x) (f y) := by
    intro x y hxy
    rintro ⟨r,c⟩ hx hy
    obtain ⟨j,b,hxj,hr,hc⟩ := (interior_mem m R F seam x r c).mp hx
    obtain ⟨l,d,hyl,_,hd⟩ := (interior_mem m R F seam y r c).mp hy
    have he : j ≠ l := fun he=>hxy (hinj x y j b d hxj (by simpa [he] using hyl))
    exact columns_disjoint m F hF hm j l he hc hd
  refine ⟨expand f L,expand_nodup f L hN (interior_nodup m R F hF hm seam) hD,?_,?_,?_⟩
  · intro x
    cases x with
    | inl x => simp [Good,expand_mem_old,hS]
    | inr p =>
      rcases p with ⟨r,c⟩
      rw [expand_mem_new]
      change (∃ x∈L,(r,c)∈f x) ↔ r < R ∧ c < m
      constructor
      · rintro ⟨x,_,hx⟩
        obtain ⟨j,b,_,hr,hc⟩ := (interior_mem m R F seam x r c).mp hx
        exact ⟨hr,(columns_bound m F hm j c hc).2⟩
      · rintro ⟨hr,hc⟩
        obtain ⟨j,hj,hcj⟩ := columns_cover m F hF hm hne c hc
        obtain ⟨x,b,hx⟩ := hcover j hj
        exact ⟨x,hS x,(interior_mem m R F seam x r c).mpr ⟨j,b,hx,hr,hcj⟩⟩
  · cases L with
    | nil => simp at hH
    | cons x L =>
      simp only [List.head?_cons,Option.some.injEq] at hH
      simp [expand,block,hH]
  · exact expand_chain f σ _ (seam_block_chain m R F hF hm hR hR0 start finish oldEdge σ seam hseam hold) L a hC

#print axioms lift_symm
#print axioms interior_nodup
#print axioms interior_mem
#print axioms lift_forward_path
#print axioms lift_backward_path
#print axioms seam_block_chain
#print axioms splice_cycle
end CompositeGenericSeamSplice
