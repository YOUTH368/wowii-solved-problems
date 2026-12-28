/- SPDX-License-Identifier: MIT -/
import OddAbsorberCycle
import OddAbsorberSelect

namespace OddAbsorberActual
open Finset AdjPairGrouping AdjPairPartition OddAbsorberCycle OddAbsorberArithmetic SignedCycleKey EPGOrbit

def localLabel {k : ℕ} (top x y : Fin k) (i : Fin 6) : Fin (2*k) :=
  ![label top false,label top true,label x false,label x true,label y false,label y true] i

theorem localLabel_inj {k : ℕ} (top x y : Fin k) (hxy : x < y) (hyt : y < top) :
    Function.Injective (localLabel top x y) := by
  intro i j
  fin_cases i <;> fin_cases j
  · intro _; rfl
  · intro he
    change label top false=label top true at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro he
    change label top false=label x false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top false=label x true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top false=label y false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top false=label y true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top true=label top false at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro _; rfl
  · intro he
    change label top true=label x false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top true=label x true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top true=label y false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label top true=label y true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x false=label top false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x false=label top true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro _; rfl
  · intro he
    change label x false=label x true at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro he
    change label x false=label y false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x false=label y true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x true=label top false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x true=label top true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x true=label x false at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro _; rfl
  · intro he
    change label x true=label y false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label x true=label y true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y false=label top false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y false=label top true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y false=label x false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y false=label x true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro _; rfl
  · intro he
    change label y false=label y true at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro he
    change label y true=label top false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y true=label top true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y true=label x false at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y true=label x true at he
    have h:=label_inj _ _ _ _ he
    omega
  · intro he
    change label y true=label y false at he
    have h:=label_inj _ _ _ _ he
    exact Bool.noConfusion h.2
  · intro _; rfl

theorem label_len {k : ℕ} (top x y : Fin k) (ht : top.val=k-1) (hk : 3≤k) (i : Fin 6) :
    len k (2*(x.val:ℤ)+1) (2*(y.val:ℤ)+1) i=((localLabel top x y i).val:ℤ)+1 := by
  fin_cases i <;> norm_num [len,localLabel,label,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> omega

theorem local_color_card {k : ℕ} (top x y : Fin k) (S : Finset (Fin (2*k)))
    (h : score (colorOf S) top+score (colorOf S) x+score (colorOf S) y=3) :
    (univ.filter (fun i : Fin 6=>localLabel top x y i∈S)).card=3 := by
  rw [card_eq_sum_ite (subset_univ _)]
  simp only [Fin.sum_univ_six,mem_filter,mem_univ,true_and]
  change (if label top false∈S then 1 else 0)+(if label top true∈S then 1 else 0)+
    (if label x false∈S then 1 else 0)+(if label x true∈S then 1 else 0)+
    (if label y false∈S then 1 else 0)+(if label y true∈S then 1 else 0)=3
  simpa [score,colorOf,add_assoc] using h

/-- Actual six-direction alternating cycle with the top pair and two
companion pairs in any balanced odd-size direction partition. -/
theorem selected_odd_absorber {k : ℕ} (hk : Odd k) (hk3 : 3≤k)
    (S : Finset (Fin (2*k))) (hS : S.card=k) :
    let top : Fin k := ⟨k-1,by omega⟩
    ∃ x y : Fin k, x < y ∧ y < top ∧
      ∃ (p : Fin 6→Fin 6) (v : Fin 6→OddAbsorberCycle.V k),
        Function.Bijective p ∧ Function.Injective v ∧
        (∀ i,localLabel top x y (p i)∈S ↔ i.val%2=0) ∧
        (∀ i,SameFold (v (i+1)-v i) (((localLabel top x y (p i)).val+1:ℕ):OddAbsorberCycle.V k)) := by
  let top : Fin k := ⟨k-1,by omega⟩
  obtain ⟨x,y,hxy,hyt,hbal⟩:=OddAbsorberSelect.select_top hk hk3 (colorOf S) (score_balance S hS)
  let S' : Finset (Fin 6) := univ.filter (fun i=>localLabel top x y i∈S)
  have hS' : S'.card=3 := local_color_card top x y S hbal
  have hxy' : x.val < y.val := hxy
  have hyt' : y.val < top.val := hyt
  have ht : top.val=k-1 := rfl
  obtain ⟨p,v,hp,hv,hcolor,he⟩:=odd_absorber_cycle k (2*(x.val:ℤ)+1) (2*(y.val:ℤ)+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) S' hS'
  refine ⟨x,y,hxy,hyt,p,v,hp,hv,?_,?_⟩
  · intro i
    simpa [S'] using hcolor i
  · intro i
    have he' := he i
    rw [label_len top x y ht hk3] at he'
    push_cast at he' ⊢
    exact he'

#print axioms localLabel_inj
#print axioms label_len
#print axioms local_color_card
#print axioms selected_odd_absorber
end OddAbsorberActual
