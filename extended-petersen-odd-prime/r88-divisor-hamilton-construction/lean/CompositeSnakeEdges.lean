import CompositeSnakePermutations

namespace CompositeSnakeEdges
open Finset EPGOrbit EPGGeneral CompositeUnitNormalize CompositeSnakePermutations

def nextIndex (N i : ℕ) := if i+1=N then 0 else i+1

def SnakeEdgeCase (A T N x y : ℕ) : Prop :=
  (∃ z<T, (x=z ∧ y=z+A) ∨ (y=z ∧ x=z+A)) ∨
  (∃ z<A, z%2=1 ∧ x=z ∧ y=z+1) ∨
  (∃ z<A, z%2=0 ∧ x=T+z ∧ y=(T+z+1)%N)

def OtherEdgeCase (A T x y : ℕ) : Prop :=
  (∃ z<A, (x=z ∧ y=T+z) ∨ (y=z ∧ x=T+z)) ∨
  (∃ z<A, z%2=0 ∧ x=z ∧ y=z+1) ∨
  (∃ z<A, z%2=1 ∧ x=T+z ∧ y=T+z+1) ∨
  (∃ z, A≤z ∧ z<T ∧ x=z ∧ y=z+1)

theorem snake_edge_class (A M T N i : ℕ) (_hA : 0<A) (hAodd : A%2=1)
    (hM : 1<M) (hT : T=A*(M-1)) (hN : N=A*M) (hi : i<N) :
    SnakeEdgeCase A T N (snakeIndex A M i) (snakeIndex A M (nextIndex N i)) := by
  have hM0 : 0<M := by omega
  let r:=i/M
  let c:=i%M
  have hr : r<A := (Nat.div_lt_iff_lt_mul hM0).mpr (by simpa [hN] using hi)
  have hc : c<M := Nat.mod_lt i hM0
  have hrep : i=c+M*r := (Nat.mod_add_div i M).symm
  have hN' : N=T+A := by
    rw [hN,hT]
    have hpred : M-1+1=M := by omega
    have he := congrArg (fun x => A*x) hpred
    rw [Nat.mul_succ] at he
    exact he.symm
  by_cases hc' : c+1<M
  · have hiNext : i+1<N := by
      have hbound : M*(r+1)≤N := by rw [hN,mul_comm A M]; exact Nat.mul_le_mul_left M (by omega)
      rw [Nat.mul_succ] at hbound
      omega
    have hnext : nextIndex N i=i+1 := by simp [nextIndex,show i+1≠N by omega]
    have hRepNext : i+1=(c+1)+M*r := by omega
    have hdiv : (i+1)/M=r := by
      rw [hRepNext,Nat.add_mul_div_left _ _ hM0,Nat.div_eq_of_lt hc',zero_add]
    have hmod : (i+1)%M=c+1 := by
      rw [hRepNext,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc']
    have hiEq : snakeIndex A M i = r + A*(if r%2=0 then c else M-1-c) := rfl
    have hnEq : snakeIndex A M (nextIndex N i) = r+A*(if r%2=0 then c+1 else M-1-(c+1)) := by
      rw [hnext,snakeIndex,hdiv,hmod]
    rw [hiEq,hnEq]
    by_cases hEven : r%2=0
    · simp only [if_pos hEven]
      apply Or.inl
      have hlt : r+A*c<T := by
        have hb := Nat.mul_le_mul_left A (show c+1≤M-1 by omega)
        rw [Nat.mul_succ,←hT] at hb
        omega
      refine ⟨r+A*c,hlt,Or.inl ⟨rfl,?_⟩⟩
      rw [Nat.mul_succ]; omega
    · simp only [if_neg hEven]
      apply Or.inl
      have hlt : r+A*(M-1-(c+1))<T := by
        have hb := Nat.mul_le_mul_left A (show M-1-(c+1)+1≤M-1 by omega)
        rw [Nat.mul_succ,←hT] at hb
        omega
      refine ⟨r+A*(M-1-(c+1)),hlt,Or.inr ⟨rfl,?_⟩⟩
      have he : M-1-c=M-1-(c+1)+1 := by omega
      rw [he,Nat.mul_succ]; omega
  · have hcLast : c=M-1 := by omega
    have hRepNext : i+1=M*(r+1) := by rw [Nat.mul_succ]; omega
    have hiEq : snakeIndex A M i = r + A*(if r%2=0 then c else M-1-c) := rfl
    by_cases hrow : r+1=A
    · have hei : i+1=N := by rw [hRepNext,hrow,hN,mul_comm]
      have heven : r%2=0 := by omega
      have hnext : nextIndex N i=0 := by simp [nextIndex,hei]
      have hlast : (T+r+1)%N=0 := by
        have h : T+r+1=N := by omega
        rw [h,Nat.mod_self]
      rw [hiEq,hnext]
      simp only [if_pos heven,hcLast,←hT]
      have hz : snakeIndex A M 0=0 := by simp [snakeIndex]
      rw [hz]
      exact Or.inr (Or.inr ⟨r,hr,heven,by omega,hlast.symm⟩)
    · have hltrow : r+1<A := by omega
      have hiNext : i+1<N := by
        rw [hRepNext,hN,mul_comm A M]
        exact Nat.mul_lt_mul_of_pos_left hltrow hM0
      have hnext : nextIndex N i=i+1 := by simp [nextIndex,show i+1≠N by omega]
      have hdiv : (i+1)/M=r+1 := by rw [hRepNext,Nat.mul_div_cancel_left _ hM0]
      have hmod : (i+1)%M=0 := by rw [hRepNext,Nat.mul_mod_right]
      have hnEq : snakeIndex A M (nextIndex N i) = r+1+A*(if (r+1)%2=0 then 0 else M-1) := by
        rw [hnext,snakeIndex,hdiv,hmod,Nat.sub_zero]
      rw [hiEq,hnEq]
      by_cases heven : r%2=0
      · have hodd : ¬(r+1)%2=0 := by omega
        simp only [if_pos heven,if_neg hodd,hcLast,←hT]
        have hlt : T+r+1<N := by omega
        exact Or.inr (Or.inr ⟨r,hr,heven,by omega,by rw [Nat.mod_eq_of_lt hlt]; omega⟩)
      · have hodd : r%2=1 := by omega
        have heven' : (r+1)%2=0 := by omega
        simp only [if_neg heven,if_pos heven',hcLast,Nat.sub_self,Nat.mul_zero,add_zero]
        exact Or.inr (Or.inl ⟨r,hr,hodd,rfl,rfl⟩)

/-- The complement formula has only the omitted A-wraps, bottom even
and top odd unit edges, and the central consecutive interval. -/
theorem other_edge_class (L T N i : ℕ) (hL : 0<L)
    (hT : 2*L+1<T) (hN : N=T+2*L+1) (hi : i<N) :
    OtherEdgeCase (2*L+1) T (otherIndex L T i) (otherIndex L T (nextIndex N i)) := by
  by_cases hlast : i+1=N
  · have hno : ¬i<4*L := by omega
    have hnext : nextIndex N i=0 := by simp [nextIndex,hlast]
    have hcur : otherIndex L T i=T := by unfold otherIndex; rw [if_neg hno]; omega
    have hz : otherIndex L T 0=0 := by simp [otherIndex,show 0<4*L by omega]
    rw [hcur,hnext,hz]
    exact Or.inl ⟨0,by omega,Or.inr ⟨rfl,by omega⟩⟩
  · have hnext : nextIndex N i=i+1 := by simp [nextIndex,hlast]
    rw [hnext]
    by_cases hPrefix : i<4*L
    · by_cases hnPrefix : i+1<4*L
      · unfold otherIndex
        rw [if_pos hPrefix,if_pos hnPrefix]
        have hr : i%4<4 := Nat.mod_lt _ (by decide)
        interval_cases hh : i%4
        · have hn0 : (i+1)%4=1 := by omega
          have hdiv : (i+1)/4=i/4 := by omega
          simp [hn0,hdiv]
          apply Or.inr; apply Or.inl
          exact ⟨2*(i/4),by omega,by omega,rfl,by omega⟩
        · have hn0 : (i+1)%4=2 := by omega
          have hdiv : (i+1)/4=i/4 := by omega
          simp [hn0,hdiv]
          exact Or.inl ⟨2*(i/4)+1,by omega,Or.inl ⟨rfl,by omega⟩⟩
        · have hn0 : (i+1)%4=3 := by omega
          have hdiv : (i+1)/4=i/4 := by omega
          simp [hn0,hdiv]
          exact Or.inr (Or.inr (Or.inl ⟨2*(i/4)+1,by omega,by omega,rfl,by omega⟩))
        · have hn0 : (i+1)%4=0 := by omega
          have hdiv : (i+1)/4=i/4+1 := by omega
          simp [hn0,hdiv]
          exact Or.inl ⟨2*(i/4)+2,by omega,Or.inr ⟨by omega,by omega⟩⟩
      · have hiEq : i+1=4*L := by omega
        have hm : i%4=3 := by omega
        have hd : i/4=L-1 := by omega
        unfold otherIndex
        rw [if_pos hPrefix,if_neg hnPrefix,hm,hd]
        norm_num
        exact Or.inl ⟨2*L,by omega,Or.inr ⟨by omega,by omega⟩⟩
    · have hnPrefix : ¬i+1<4*L := by omega
      unfold otherIndex
      rw [if_neg hPrefix,if_neg hnPrefix]
      by_cases hstart : i=4*L
      · exact Or.inr (Or.inl ⟨2*L,by omega,by omega,by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨2*L+(i-4*L),by omega,by omega,rfl,by omega⟩))

#print axioms snake_edge_class
#print axioms other_edge_class

end CompositeSnakeEdges
