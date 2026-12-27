/- SPDX-License-Identifier: MIT -/
import Std

namespace ParityWeights

def prefixCost (ws : List Int) (q : Nat) : Int := (ws.take q).sum

theorem prefix_increment (ws : List Int) (r : Nat) (hr : r<ws.length) :
    prefixCost ws (r+1)=prefixCost ws r+ws[r] := by
  unfold prefixCost
  rw [List.take_succ_eq_append_getElem hr,List.sum_append]
  simp

/-- Lower bound from constant lower bound on all consecutive increments. -/
theorem telescoping_lower (f : Nat→Int) (a b : Nat) (hab : a≤b) (c : Int)
    (h : ∀ i,a≤i → i<b → c≤f (i+1)-f i) :
    f a+((b:Int)-(a:Int))*c≤f b := by
  induction b generalizing a with
  | zero =>
    have he : a=0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; simp
    · have hab' : a≤b := by omega
      have hl := ih a hab' (fun i hi hlt=>h i hi (by omega))
      have hg := h b hab' (by omega)
      have heq : ((↑(b+1):Int)-↑a)*c = ((↑b:Int)-↑a)*c+c := by
        have hcast : ((↑(b+1):Int)-↑a)=((↑b:Int)-↑a)+1 := by omega
        rw [hcast,Int.add_mul,Int.one_mul]
      rw [heq]
      omega

theorem telescoping_upper (f : Nat→Int) (a b : Nat) (hab : a≤b) (c : Int)
    (h : ∀ i,a≤i → i<b → f (i+1)-f i≤c) :
    f b≤f a+((b:Int)-(a:Int))*c := by
  have hh := telescoping_lower (fun i=>-f i) a b hab (-c)
    (fun i hi hj=>by have := h i hi hj;omega)
  simp only [Int.mul_neg] at hh
  omega

/-- Every affine extension of a prefix-sum step is a global lower
support on the integer interval, for sorted weights. -/
theorem prefix_support (ws : List Int) (hs : ws.Pairwise (·≤·))
    (q r : Nat) (hq : q≤ws.length) (hr : r<ws.length) :
    prefixCost ws r+((q:Int)-(r:Int))*ws[r]≤prefixCost ws q := by
  by_cases hqr : r≤q
  · apply telescoping_lower _ r q hqr
    intro i hir hiq
    have hi : i<ws.length := by omega
    rw [prefix_increment ws i hi]
    have H : ws[r]≤ws[i] := by
      by_cases he : r=i
      · subst i; exact Int.le_refl _
      · exact List.pairwise_iff_getElem.mp hs r i hr hi (by omega)
    omega
  · have hqr' : q≤r := by omega
    have hu := telescoping_upper (prefixCost ws) q r hqr' ws[r] (fun i hi hir=>by
      have hi' : i<ws.length := by omega
      rw [prefix_increment ws i hi']
      have H := List.pairwise_iff_getElem.mp hs i r hi' hr hir
      omega)
    have he : ((r:Int)-(q:Int))*ws[r] = -(((q:Int)-(r:Int))*ws[r]) := by
      have hx : ((r:Int)-(q:Int)) = -((q:Int)-(r:Int)) := by omega
      rw [hx,Int.neg_mul]
    rw [he] at hu
    omega

/-- At every feasible integer multiplicity, the epigraph is exactly the
intersection of all supporting-line inequalities. The zero lower bound
handles an empty class and nonnegative weights. -/
theorem prefix_epigraph (ws : List Int) (hs : ws.Pairwise (·≤·))
    (hn : ∀ w∈ws,0≤w) (q : Nat) (hq : q≤ws.length) (z : Int) :
    prefixCost ws q≤z ↔ 0≤z ∧
      ∀ r (hr : r<ws.length),prefixCost ws r+((q:Int)-(r:Int))*ws[r]≤z := by
  have hpos : ∀ n, n≤ws.length → 0≤prefixCost ws n := by
    intro n hn'
    induction n with
    | zero=>simp [prefixCost]
    | succ n ih=>
      have h := hn ws[n] (List.getElem_mem (by omega))
      rw [prefix_increment ws n (by omega)]
      have H:=ih (by omega)
      omega
  constructor
  · intro h
    exact ⟨Int.le_trans (hpos q hq) h,fun r hr=>Int.le_trans (prefix_support ws hs q r hq hr) h⟩
  · rintro ⟨hz,h⟩
    by_cases hlt : q<ws.length
    · have H := h q hlt
      simpa using H
    · by_cases h0 : q=0
      · subst q;simpa [prefixCost] using hz
      · let r := q-1
        have hr : r<ws.length := by dsimp [r];omega
        have he : q=r+1 := by dsimp [r];omega
        have H := h r hr
        have hex : ((q:Int)-(r:Int))=1 := by omega
        rw [hex,Int.one_mul] at H
        rw [he,prefix_increment ws r hr]
        exact H

/-- Among all q-element sublists of sorted weights, the q smallest
weights attain the least sum, counting repeated equal weights as
separate occurrences. -/
theorem sorted_prefix_le_sublist (ws ys : List Int)
    (hs : ws.Pairwise (·≤·)) (hsub : ys.Sublist ws) :
    prefixCost ws ys.length≤ys.sum := by
  induction hsub with
  | slnil=>simp [prefixCost]
  | cons a hsub ih =>
    obtain ⟨ha,hs'⟩ := List.pairwise_cons.mp hs
    rename_i xs zs
    have hL := hsub.length_le
    cases he : xs.length with
    | zero=> have hx : xs=[] := List.length_eq_zero_iff.mp he
             subst xs
             simp [prefixCost]
    | succ n =>
      have hn : n<zs.length := by omega
      have H := ha zs[n] (List.getElem_mem hn)
      have hi := ih hs'
      rw [he,prefix_increment zs n hn] at hi
      change a + prefixCost zs n ≤ _
      omega
  | cons_cons a hsub ih =>
    have hs' := (List.pairwise_cons.mp hs).2
    have H := ih hs'
    simp only [List.length_cons,prefixCost,List.take_succ_cons,List.sum_cons] at H ⊢
    omega

theorem sorted_prefix_minimum (ws : List Int) (hs : ws.Pairwise (·≤·))
    (q : Nat) (hq : q≤ws.length) :
    ∃ ys : List Int,ys.Sublist ws ∧ ys.length=q ∧
      ys.sum=prefixCost ws q ∧
      ∀ zs : List Int,zs.Sublist ws → zs.length=q → ys.sum≤zs.sum := by
  refine ⟨ws.take q,List.take_sublist _ _,by simp [List.length_take,Nat.min_eq_left hq],rfl,?_⟩
  intro zs hz hlen
  have h := sorted_prefix_le_sublist ws zs hs hz
  rw [hlen] at h
  exact h

#print axioms prefix_increment
#print axioms telescoping_lower
#print axioms telescoping_upper
#print axioms prefix_support
#print axioms prefix_epigraph
#print axioms sorted_prefix_le_sublist
#print axioms sorted_prefix_minimum
end ParityWeights
