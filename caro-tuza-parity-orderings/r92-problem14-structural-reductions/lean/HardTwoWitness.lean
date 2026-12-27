/- SPDX-License-Identifier: MIT -/
import Problem14OrderLift

namespace Problem14
open GraphDeletionBridge ComponentOrderCost
variable {V : Type}

theorem defectA_zero_or_odd (a b : Nat) (h : a=0 ∨ a%2=1) :
    defect false a b=0 := by
  rcases h with rfl|h
  · rfl
  · exact defectA_odd _ _ h

/-- A block of pairwise nonadjacent vertices may be appended in any
order if all have an allowed earlier-neighbor count before the block. -/
theorem independent_block_zero (A : V→V→Bool) (before block : List V)
    (hind : ∀ u∈block,∀ v∈block,A u v=false)
    (hcnt : ∀ v∈block,before.countP (A v)=0 ∨ before.countP (A v)%2=1) :
    rawCost A false before block=0 := by
  induction block generalizing before with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=hcnt x List.mem_cons_self
    simp only [rawCost,defectA_zero_or_odd _ _ hx,Nat.zero_add]
    apply ih
    · intro u hu v hv
      exact hind u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    · intro v hv
      rw [List.countP_append]
      have hno := hind v (List.mem_cons_of_mem _ hv) x List.mem_cons_self
      simp only [List.countP_cons,List.countP_nil,hno,Bool.false_eq_true,if_false,Nat.add_zero]
      exact hcnt v (List.mem_cons_of_mem _ hv)

/-- Canonical hard case with exactly two odd vertices on either side.
The two even groups may have arbitrary even cardinalities. -/
inductive HardTwoVertex (s t : Nat) where
  | a1 | a2 | b1 | b2
  | x : Fin s→HardTwoVertex s t
  | y : Fin t→HardTwoVertex s t
deriving DecidableEq, Repr

open HardTwoVertex in
def hardTwoAdj {s t : Nat} : HardTwoVertex s t→HardTwoVertex s t→Bool
  | a1,b1 | b1,a1 | a2,b2 | b2,a2 => true
  | a1,y _ | a2,y _ | y _,a1 | y _,a2 => true
  | b1,x _ | b2,x _ | x _,b1 | x _,b2 => true
  | _,_ => false

def xList (s t : Nat) : List (HardTwoVertex s t) :=
  (List.finRange s).map HardTwoVertex.x

def yList (s t : Nat) : List (HardTwoVertex s t) :=
  (List.finRange t).map HardTwoVertex.y

open HardTwoVertex in
def hardTwoVertices (s t : Nat) : List (HardTwoVertex s t) :=
  [a1,a2,b1,b2]++xList s t++yList s t

open HardTwoVertex in
def hardTwoOrder (s t : Nat) (ht : 0<t) : List (HardTwoVertex s t) :=
  (yList s t).drop 1 ++ [a2,y ⟨0,ht⟩,b1] ++ xList s t ++ [b2,a1]

open HardTwoVertex in
theorem hardTwo_perm (s t : Nat) (ht : 0<t) :
    (hardTwoVertices s t).Perm (hardTwoOrder s t ht) := by
  have hhead : (yList s t).take 1=[y ⟨0,ht⟩] := by
    cases t with
    | zero=>omega
    | succ t=>simp [yList,List.finRange_succ]
  have hsplit := List.take_append_drop 1 (yList s t)
  rw [hhead] at hsplit
  let Y := (yList s t).drop 1
  let X := xList s t
  let y0 : HardTwoVertex s t := y ⟨0,ht⟩
  have htail : ([a1,a2,b1,b2]++X++[y0]).Perm ([a2,y0,b1]++X++[b2,a1]) := by
    have h₁ : (a1::([a2,b1,b2]++X++[y0])).Perm (([a2,b1,b2]++X++[y0])++[a1]) := by
      simpa only [List.append_nil] using
        (List.perm_middle (a:=a1) (l₁:=[a2,b1,b2]++X++[y0]) (l₂:=[])).symm
    have h₂ : (([a2,b1,b2]++X++[y0])++[a1]).Perm ([a2,b1]++X++[y0,b2,a1]) := by
      simp only [List.cons_append,List.nil_append,List.append_assoc]
      apply List.Perm.cons
      apply List.Perm.cons
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (List.perm_middle (a:=b2) (l₁:=X++[y0]) (l₂:=[a1])).symm
    have h₃ : ([a2,b1]++X++[y0,b2,a1]).Perm ([a2,y0,b1]++X++[b2,a1]) := by
      simp only [List.cons_append,List.nil_append]
      apply List.Perm.cons
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (List.perm_middle (a:=y0) (l₁:=b1::X) (l₂:=[b2,a1]))
    have h₁' : ([a1,a2,b1,b2]++X++[y0]).Perm (([a2,b1,b2]++X++[y0])++[a1]) := h₁
    exact h₁'.trans (h₂.trans h₃)
  have hStart : hardTwoVertices s t = ([a1,a2,b1,b2]++X++[y0])++Y := by
    unfold hardTwoVertices
    change [a1,a2,b1,b2]++X++yList s t = _
    have hs' : yList s t=[y0]++Y := hsplit.symm
    rw [hs']
    simp only [List.append_assoc]
  have hEnd : hardTwoOrder s t ht=Y++([a2,y0,b1]++X++[b2,a1]) := by
    simp [hardTwoOrder,Y,X,y0,List.append_assoc]
  rw [hStart,hEnd]
  exact List.perm_append_comm.trans (htail.append_left Y)

open HardTwoVertex in
theorem hardTwo_cost_zero (s t : Nat) (ht : 0<t) (hs : s%2=0) (htEven : t%2=0) :
    rawCost hardTwoAdj false [] (hardTwoOrder s t ht)=0 := by
  let Y := (yList s t).drop 1
  let X := xList s t
  have hy (u : HardTwoVertex s t) (hu : u∈Y) : ∃ i,u=y i := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.drop_subset 1 (yList s t) hu)
    exact ⟨i,rfl⟩
  have hx (u : HardTwoVertex s t) (hu : u∈X) : ∃ i,u=x i := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨i,rfl⟩
  have hY : rawCost hardTwoAdj false [] Y=0 := by
    apply independent_block_zero
    · intro u hu v hv
      obtain ⟨i,rfl⟩ := hy u hu
      obtain ⟨j,rfl⟩ := hy v hv
      rfl
    · intro v hv;exact Or.inl rfl
  have hYlen : Y.length=t-1 := by simp [Y,yList]
  have hXlen : X.length=s := by simp [X,xList]
  have hYa2 : Y.countP (hardTwoAdj a2)=t-1 := by
    rw [←hYlen]
    exact List.countP_eq_length.mpr (fun u hu=>by obtain ⟨i,rfl⟩ := hy u hu;rfl)
  have hYa1 : Y.countP (hardTwoAdj a1)=t-1 := by
    rw [←hYlen]
    exact List.countP_eq_length.mpr (fun u hu=>by obtain ⟨i,rfl⟩ := hy u hu;rfl)
  have hYb1 : Y.countP (hardTwoAdj b1)=0 := by
    apply List.countP_eq_zero.mpr
    intro u hu
    obtain ⟨i,rfl⟩ := hy u hu
    simp [hardTwoAdj]
  have hYb2 : Y.countP (hardTwoAdj b2)=0 := by
    apply List.countP_eq_zero.mpr
    intro u hu
    obtain ⟨i,rfl⟩ := hy u hu
    simp [hardTwoAdj]
  have hYX (i : Fin s) : Y.countP (hardTwoAdj (x i))=0 := by
    apply List.countP_eq_zero.mpr
    intro u hu
    obtain ⟨j,rfl⟩ := hy u hu
    simp [hardTwoAdj]
  have hYY (i : Fin t) : Y.countP (hardTwoAdj (y i))=0 := by
    apply List.countP_eq_zero.mpr
    intro u hu
    obtain ⟨j,rfl⟩ := hy u hu
    simp [hardTwoAdj]
  have hXb2 : X.countP (hardTwoAdj b2)=s := by
    exact (List.countP_eq_length.mpr (fun u hu=>by obtain ⟨i,rfl⟩ := hx u hu;rfl)).trans hXlen
  have hXa1 : X.countP (hardTwoAdj a1)=0 := by
    apply List.countP_eq_zero.mpr
    intro u hu
    obtain ⟨i,rfl⟩ := hx u hu
    simp [hardTwoAdj]
  let y0 : HardTwoVertex s t:=y ⟨0,ht⟩
  have hXcost : rawCost hardTwoAdj false (Y++[a2,y0,b1]) X=0 := by
    apply independent_block_zero
    · intro u hu v hv
      obtain ⟨i,rfl⟩ := hx u hu
      obtain ⟨j,rfl⟩ := hx v hv
      rfl
    · intro u hu
      obtain ⟨i,rfl⟩ := hx u hu
      right
      simp [List.countP_append,hYX,y0,hardTwoAdj]
  have hOddY : (t-1)%2=1 := by omega
  have hOddX : (s+1)%2=1 := by omega
  have hOddA : (t+1)%2=1 := by omega
  change rawCost hardTwoAdj false [] (Y++[a2,y0,b1]++X++[b2,a1])=0
  rw [rawCostA_append,rawCostA_append,rawCostA_append,hY]
  simp only [List.nil_append,hXcost,Nat.add_zero,Nat.zero_add]
  simp [rawCost,List.countP_append,List.countP_cons,List.append_assoc,hYa2,hYa1,hYb1,hYb2,hYY,hXb2,hXa1,y0,
    hardTwoAdj,defect,hOddY] <;> omega
  
theorem hardTwo_TypeA (s t : Nat) (ht : 0<t) (hs : s%2=0) (htEven : t%2=0) :
    TypeA hardTwoAdj (hardTwoVertices s t) :=
  ⟨hardTwoOrder s t ht,hardTwo_perm s t ht,hardTwo_cost_zero s t ht hs htEven⟩

#print axioms independent_block_zero
#print axioms hardTwo_perm
#print axioms hardTwo_cost_zero
#print axioms hardTwo_TypeA
end Problem14
