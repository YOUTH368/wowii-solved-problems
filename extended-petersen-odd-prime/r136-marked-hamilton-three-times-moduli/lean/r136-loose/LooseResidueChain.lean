/- SPDX-License-Identifier: MIT -/
import LooseLiftAssembly
import Mathlib.Data.Finset.Interval
namespace LooseResidueChain
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly
variable {R Q:Type*} [DecidableEq Q] [AddGroup R] [AddGroup Q]
def band (e:ℕ→Q) (a l:ℕ) : Finset Q := (Icc a (a+l)).image e

omit [AddGroup Q] in
theorem mem_band (e:ℕ→Q) (a l i:ℕ) (h:a≤i) (h':i≤a+l) : e i∈band e a l :=
  mem_image.mpr ⟨i,mem_Icc.mpr ⟨h,h'⟩,rfl⟩

def chain (e:ℕ→Q) (b:R) (a:ℕ) : ℕ→List (Q×R)
 | 0=>[]
 | t+1=>(e (a+2*t),b)::chain e b a t

omit [DecidableEq Q] in
theorem path_eq (rho:R→+Q) (e:ℕ→Q) (b:R)
    (hstep:∀i,e (i+1)=e i+rho b) (a:ℕ) (i:Fin 3) :
    path (e a) (rho b) i=e (a+i.val) := by
  fin_cases i
  · simp [path]
  · simp [path,hstep]
  · change path (e a) (rho b) 2=e (a+2)
    simp [path,show a+2=(a+1)+1 by omega,hstep]

theorem chain_grows (rho:R→+Q) (e:ℕ→Q) (b:R)
    (hstep:∀i,e (i+1)=e i+rho b) (g:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (q:Q)
    (a t:ℕ) (hbound:a+2*t<g) (P:Finset Q) (S:List (Q×R))
    (hP:Growth q P (residuePaths rho S))
    (hstart:e a∈P) (hfresh:∀i,a<i→i≤a+2*t→e i∉P) :
    Growth q (P∪band e a (2*t)) (residuePaths rho (chain e b a t++S)) := by
  induction t with
  | zero =>
    have h : band e a 0={e a} := by simp [band]
    simpa [chain,h,insert_eq_of_mem hstart] using hP
  | succ t ih =>
    have prev:=ih (by omega) (fun i hi hj=>hfresh i hi (by omega))
    let T:=path (e (a+2*t)) (rho b)
    have he:∀i:Fin 3,T i=e (a+2*t+i.val):=path_eq rho e b hstep _
    have h0:T 0∈P∪band e a (2*t):=by rw [he];exact mem_union_right _ (mem_band e a _ _ (by omega) (by simp))
    have hnew:∀i:Fin 3,i≠0→T i∉P∪band e a (2*t) := by
      intro i hi hm
      rw [he] at hm
      have hp:0<i.val:=by omega
      rcases mem_union.mp hm with hm|hm
      · exact hfresh _ (by omega) (by have:=i.isLt;omega) hm
      · obtain ⟨v,hv,hv'⟩:=mem_image.mp hm
        have hv0:=mem_Icc.mp hv
        have hh:=hinj (show v∈Set.Iio g by simp;omega) (show a+2*t+i.val∈Set.Iio g by simp;have:=i.isLt;omega) hv'
        omega
    have hTi:Function.Injective T := by
      intro i j hij
      rw [he,he] at hij
      apply Fin.ext
      have :=hinj (show a+2*t+i.val∈Set.Iio g by simp;have:=i.isLt;omega)
        (show a+2*t+j.val∈Set.Iio g by simp;have:=j.isLt;omega) hij
      omega
    have hout:=Growth.cons T 0 prev h0 hnew hTi
    have hset:P∪band e a (2*t)∪rows T=P∪band e a (2*(t+1)) := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx|hx
        · rcases mem_union.mp hx with hx|hx
          · exact mem_union_left _ hx
          · obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
            exact mem_union_right _ (mem_band e a _ i (mem_Icc.mp hi).1 (by have: i≤a+2*t:=(mem_Icc.mp hi).2;omega))
        · obtain ⟨i,_,rfl⟩:=mem_image.mp hx
          rw [he]
          exact mem_union_right _ (mem_band e a _ _ (by omega) (by have:=i.isLt;omega))
      · intro hx
        rcases mem_union.mp hx with hx|hx
        · exact mem_union_left _ (mem_union_left _ hx)
        · obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
          obtain ⟨hi1,hi2⟩:=mem_Icc.mp hi
          by_cases h:i≤a+2*t
          · exact mem_union_left _ (mem_union_right _ (mem_band e a _ i hi1 h))
          · let j:Fin 3 := ⟨i-(a+2*t),by omega⟩
            exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,by rw [he];congr 1;dsimp [j];omega⟩)
    rw [hset] at hout
    exact hout

#print axioms chain_grows
end LooseResidueChain
