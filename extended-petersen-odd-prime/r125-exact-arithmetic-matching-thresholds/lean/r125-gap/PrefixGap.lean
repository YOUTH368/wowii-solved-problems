/- SPDX-License-Identifier: MIT -/
import GapFormula
namespace BooleanMeasure
open Finset
open scoped BigOperators
variable {n j : ℕ}
def initialSegment (n j : ℕ) : Cube n := univ.filter fun i => i.val < j

theorem prefix_map (h : j ≤ n) :
    univ.map (Fin.castLEEmb h) = initialSegment n j := by
  ext x
  simp only [mem_map,mem_univ,true_and,initialSegment,mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    exact i.isLt
  · intro hx
    exact ⟨⟨x.val,hx⟩,Fin.ext rfl⟩

theorem prefix_card (h : j ≤ n) : (initialSegment n j).card = j := by
  rw [←prefix_map h,card_map,card_univ,Fintype.card_fin]

theorem rank_le (e:Fin j ↪o Fin n) (i:Fin j) : i.val ≤ (e i).val := by
  obtain ⟨t,ht⟩:=i
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hprev : t < j := by omega
    have hlt : (⟨t,hprev⟩:Fin j) < ⟨t+1,ht⟩ := by exact Nat.lt_succ_self t
    have he:=e.strictMono hlt
    have hh:=ih hprev
    change (e ⟨t,hprev⟩).val < (e ⟨t+1,ht⟩).val at he
    change t + 1 ≤ (e ⟨t+1,ht⟩).val
    change t ≤ (e ⟨t,hprev⟩).val at hh
    omega

theorem prefix_product_gap (p : Fin n→ℚ) (hp:∀ i,0<p i∧p i<1/2)
    (hs:StrictAnti p) (S:Cube n) :
    andGap p (complementBias p) (initialSegment n S.card) ≤ andGap p (complementBias p) S ∧
    (andGap p (complementBias p) (initialSegment n S.card) = andGap p (complementBias p) S →
      S = initialSegment n S.card) := by
  have hc : S.card ≤ n := by simpa using card_le_univ S
  let e:=S.orderEmbOfFin rfl
  let f:=Fin.castLEEmb hc
  have hS : univ.map e.toEmbedding=S:=map_orderEmbOfFin_univ S rfl
  have hP : univ.map f=initialSegment n S.card:=prefix_map hc
  have hle (i:Fin S.card) : f i ≤ e i := rank_le e i
  have hl (i:Fin S.card) : p (e i) ≤ p (f i) := hs.antitone (hle i)
  have hpos (i:Fin S.card) : 0 ≤ p (e i) := (hp _).1.le
  have hpos' (i:Fin S.card) : 0 ≤ 1-p (f i) := by linarith [(hp (f i)).2]
  have hprod := prod_le_prod (s:= (univ:Finset (Fin S.card))) (fun i _=>hpos i) (fun i _=>hl i)
  have hprod' := prod_le_prod (s:= (univ:Finset (Fin S.card))) (fun i _=>hpos' i)
    (fun i _=>sub_le_sub_left (hl i) 1)
  have hgapP : andGap p (complementBias p) (initialSegment n S.card) =
      (∏ i, (1-p (f i)))-(∏ i,p (f i)) := by
    rw [←hP]
    simp [andGap,complementBias,prod_map]
  have hgapS : andGap p (complementBias p) S =
      (∏ i, (1-p (e i)))-(∏ i,p (e i)) := by
    conv_lhs => rw [←hS]
    simp [andGap,complementBias,prod_map]
  rw [hgapP,hgapS]
  constructor
  · linarith
  · intro he
    by_contra hne
    have hdiff : ∃ i,e i≠f i := by
      by_contra h
      push Not at h
      have hef : e.toEmbedding=f:=Function.Embedding.ext h
      rw [hef,hP] at hS
      exact hne hS.symm
    obtain ⟨i,hi⟩:=hdiff
    have hh : f i < e i := lt_of_le_of_ne (hle i) hi.symm
    have hstrict := prod_lt_prod (s:= (univ:Finset (Fin S.card)))
      (fun i _=>(hp (e i)).1) (fun i _=>hl i) ⟨i,mem_univ _,hs hh⟩
    linarith

#print axioms prefix_card
#print axioms rank_le
#print axioms prefix_product_gap
end BooleanMeasure
