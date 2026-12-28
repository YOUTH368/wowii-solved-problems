/- SPDX-License-Identifier: MIT -/
import PrimarySelected
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace PrimaryRemaining
open Finset ThreeMClassCount PrimaryInventory PrimarySelected

def rem (t:ℕ) (X R:Finset ℕ) (d:ℕ):=cf t X d\R

def cost (J:Finset ℕ) (Y:ℕ→Finset ℕ):ℕ:=∑d∈J,((Y d).card+1)/2

theorem cost_eq (J:Finset ℕ) (Y:ℕ→Finset ℕ):
    2*cost J Y=(∑d∈J,(Y d).card)+((J.filter fun d=>(Y d).card%2=1).card) := by
  rw [cost,Finset.mul_sum]
  have he : ∑d∈J,(2*(((Y d).card+1)/2)) = ∑d∈J,((Y d).card+(if (Y d).card%2=1 then 1 else 0)) := by
    apply sum_congr rfl
    intro d _
    split <;> omega
  rw [he,sum_add_distrib,sum_boole]
  simp

theorem remaining_cost {t:ℕ} (ht:0<t) {X S R:Finset ℕ}
    (hD:S⊆oddSel t X)
    (hR:∀d∈J t,(R∩cf t X d).card=if d∈S then 1 else 0) :
    cost (J t) (rem t X R)+S.card=((D' t X).card+(oddSel t X).card)/2 := by
  have hsub:S⊆J t:=hD.trans (filter_subset _ _)
  have hs : ∑ d∈J t,((((cf t X d)\R).card+1)/2+(if d∈S then 1 else 0)) =
      ∑ d∈J t,((cf t X d).card+1)/2 := by
    apply sum_congr rfl
    intro d hd
    rw [card_sdiff,hR d hd]
    by_cases h:d∈S
    · have hp:=(mem_filter.mp (hD h)).2
      simp only [if_pos h]
      omega
    · simp [h]
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub] at hs
  simp only [Nat.cast_id] at hs
  have he:=cost_eq (J t) (cf t X)
  rw [←D'_sum ht X] at he
  change 2*cost (J t) (cf t X)=(D' t X).card+(oddSel t X).card at he
  change cost (J t) (rem t X R)+S.card=cost (J t) (cf t X) at hs
  omega

theorem rem_split {t m:ℕ} (X R:Finset ℕ) :
    cost (JA t m) (rem t X R)+cost (JC t m) (rem t X R)=cost (J t) (rem t X R):=by
  unfold cost
  rw [←sum_union (J_dis t m),J_split]

theorem C_cost_bound (t m:ℕ) (X R:Finset ℕ) (ho:Odd t) (ht:0<t):
    2*cost (JC t m) (rem t X R)≤(C t m).card+Q t := by
  have hsub:∀d,rem t X R d⊆cl t d:=(fun d => sdiff_subset.trans inter_subset_right)
  have hmono : cost (JC t m) (rem t X R)≤cost (JC t m) (cl t):=by
    unfold cost
    apply sum_le_sum
    intro d _
    have:=card_le_card (hsub d)
    omega
  have he:=cost_eq (JC t m) (cl t)
  have hc:(C t m).card=∑d∈JC t m,(cl t d).card:=by
    unfold C;apply card_biUnion;intro d _ e _ h;exact cl_dis h
  rw [←hc] at he
  have hQ:((JC t m).filter fun d=>(cl t d).card%2=1).card≤Q t:=by
    rw [←selected_Q_eq ho ht]
    apply card_le_card
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  omega

theorem cost_le_card (J:Finset ℕ) (Y:ℕ→Finset ℕ)
    (hdis:∀d∈J,∀e∈J,d≠e→Disjoint (Y d) (Y e)) : cost J Y≤(J.biUnion Y).card := by
  rw [card_biUnion hdis]
  apply sum_le_sum
  intro d _
  omega

theorem union_rem {t:ℕ} {X R:Finset ℕ} {J0:Finset ℕ} :
    J0.biUnion (rem t X R)=(X∩J0.biUnion (cl t))\R := by
  ext x
  simp only [mem_biUnion,rem,cf,mem_inter,mem_sdiff]
  constructor
  · rintro ⟨d,hd,⟨hx,hc⟩,hr⟩;exact ⟨⟨hx,d,hd,hc⟩,hr⟩
  · rintro ⟨⟨hx,d,hd,hc⟩,hr⟩;exact ⟨d,hd,⟨hx,hc⟩,hr⟩

theorem R_card {t:ℕ} (ht:0<t) {X S R:Finset ℕ} (hR0:R⊆D' t X)
    (hS:S⊆J t) (hR:∀d∈J t,(R∩cf t X d).card=if d∈S then 1 else 0):
    R.card=S.card := by
  have hu:R=(J t).biUnion (fun d=>R∩cf t X d):=by
    ext x
    constructor
    · intro hx
      have h:=hR0 hx
      obtain ⟨d,hd,hc⟩:=mem_biUnion.mp ((D_classes ht) ▸ (mem_inter.mp h).2)
      exact mem_biUnion.mpr ⟨d,hd,mem_inter.mpr ⟨hx,mem_inter.mpr ⟨(mem_inter.mp h).1,hc⟩⟩⟩
    · intro hx
      obtain ⟨d,hd,hx⟩:=mem_biUnion.mp hx
      exact (mem_inter.mp hx).1
  rw [hu,card_biUnion]
  · rw [sum_congr rfl hR,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hS]
    simp
  · intro d _ e _ h
    exact (cf_disjoint h).mono inter_subset_right inter_subset_right

#print axioms remaining_cost
#print axioms rem_split
#print axioms C_cost_bound
#print axioms R_card
end PrimaryRemaining
