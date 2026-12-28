/- SPDX-License-Identifier: MIT -/
import LooseResidueChain
namespace LooseChainMultiplicity
open Finset LooseGadgetLift LooseLiftFamily LooseLiftAssembly LooseResidueChain
variable {R Q:Type*} [DecidableEq Q] [AddGroup R] [AddGroup Q]

omit [AddGroup Q] in
theorem mult_append (q:Q) (X Y:List (G Q)) :
    multiplicity q (X++Y)=multiplicity q X+multiplicity q Y := by
  induction X with
  | nil=>simp [multiplicity]
  | cons T X ih=>simp [multiplicity,ih,Nat.add_assoc]

omit [AddGroup Q] in
theorem band_mono (e:ℕ→Q) (a l m:ℕ) (h:l≤m) : band e a l⊆band e a m := by
  intro q hq
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
  exact mem_band e _ _ _ (mem_Icc.mp hi).1 (by have: i≤a+l:=(mem_Icc.mp hi).2;omega)

theorem chain_mult (rho:R→+Q) (e:ℕ→Q) (b:R)
    (hstep:∀i,e (i+1)=e i+rho b) (g:ℕ)
    (hinj:Set.InjOn e (Set.Iio g)) (a t:ℕ) (hb:a+2*t<g) (q:Q) :
    multiplicity q (residuePaths rho (chain e b a t))≤
      if q∈band e a (2*t) then (if q=e a ∨ q=e (a+2*t) then 1 else 2) else 0 := by
  induction t with
  | zero => simp [chain,residuePaths,multiplicity]
  | succ t ih =>
    let T:=path (e (a+2*t)) (rho b)
    have he:∀i:Fin 3,T i=e (a+2*t+i.val):=path_eq rho e b hstep _
    have hprev:=ih (by omega)
    change (if q∈rows T then 1 else 0)+multiplicity q (residuePaths rho (chain e b a t))≤_
    have hmono:=band_mono e a (2*t) (2*(t+1)) (by omega)
    have hsub : rows T⊆band e a (2*(t+1)) := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      rw [he]
      exact mem_band e _ _ _ (by omega) (by have:=i.isLt;omega)
    have hmeet: q∈rows T→q∈band e a (2*t)→q=e (a+2*t) := by
      intro hT hP
      obtain ⟨i,_,hi⟩:=mem_image.mp hT
      obtain ⟨v,hv,hv'⟩:=mem_image.mp hP
      rw [he] at hi
      have hv0:=mem_Icc.mp hv
      have hh:=hinj (show v∈Set.Iio g by simp;omega)
        (show a+2*t+i.val∈Set.Iio g by simp;have:=i.isLt;omega) (hv'.trans hi.symm)
      rw [←hi]
      congr 1
      omega
    have hend: q=e (a+2*(t+1))→q∉band e a (2*t) := by
      intro hq hm
      obtain ⟨v,hv,hv'⟩:=mem_image.mp hm
      have hv0:=mem_Icc.mp hv
      have hh:=hinj (show v∈Set.Iio g by simp;omega)
        (show a+2*(t+1)∈Set.Iio g by simp;omega) (hv'.trans hq)
      omega
    have hbegin: q=e a→q∈rows T→t=0 := by
      intro hq hm
      obtain ⟨i,_,hi⟩:=mem_image.mp hm
      rw [he] at hi
      have hh:=hinj (show a∈Set.Iio g by simp;omega)
        (show a+2*t+i.val∈Set.Iio g by simp;have:=i.isLt;omega) (hq.symm.trans hi.symm)
      omega
    by_cases hnew:q∈band e a (2*(t+1))
    · simp only [hnew,if_true]
      by_cases hT:q∈rows T <;> simp only [hT,if_true,if_false]
      · by_cases hP:q∈band e a (2*t)
        · have hm:=hmeet hT hP
          have hqend:q=e a ∨ q=e (a+2*t):=Or.inr hm
          simp only [hP,hqend,if_true] at hprev
          have hne:q≠e (a+2*(t+1)):=fun h=>hend h hP
          by_cases hq:q=e a
          · have ht:=hbegin hq hT
            subst t
            simp [chain,residuePaths,multiplicity,hq]
          · simp only [hq,hne,or_self,if_false]
            omega
        · simp only [hP,if_false] at hprev
          split <;> omega
      · by_cases hP:q∈band e a (2*t)
        · simp only [hP,if_true] at hprev
          have hne:q≠e (a+2*(t+1)):=fun h=>hend h hP
          by_cases hq:q=e a
          · simpa [hq] using hprev
          · simp only [hq,hne,or_self,if_false]
            split at hprev <;> omega
        · simp only [hP,if_false] at hprev
          split <;> omega
    · have hP:q∉band e a (2*t):=fun h=>hnew (hmono h)
      have hT:q∉rows T:=fun h=>hnew (hsub h)
      simpa [hnew,hP,hT] using hprev

#print axioms mult_append
#print axioms chain_mult
end LooseChainMultiplicity
