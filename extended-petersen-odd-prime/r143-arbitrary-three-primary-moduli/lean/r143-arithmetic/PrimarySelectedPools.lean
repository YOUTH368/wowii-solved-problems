/- SPDX-License-Identifier: MIT -/
import PrimaryRemaining
namespace PrimarySelectedPools
open Finset ThreeMClassCount PrimaryInventory PrimarySelected PrimaryRemaining

theorem D_U_dis (t:ℕ):Disjoint (D t) (U t):=(ThreeMInventory.U_div3_disjoint t).symm

theorem B_D_dis (t:ℕ):Disjoint (B t) (D t):=sdiff_disjoint.mono Subset.rfl subset_union_left

theorem B_U_dis (t:ℕ):Disjoint (B t) (U t):=sdiff_disjoint.mono Subset.rfl subset_union_right

theorem D'_union {t m:ℕ} (ht:0<t) (X:Finset ℕ) : A' t m X∪C' t m X=D' t X:=by
  unfold A' C' D'
  rw [←A_C_eq (m:=m) ht,inter_union_distrib_left]

theorem full_union {t:ℕ} {X:Finset ℕ} (hX:X⊆host (n t)): D' t X∪B' t X∪U' t X=X := by
  ext x
  simp only [D',B',U',B,mem_union,mem_inter,mem_sdiff]
  constructor
  · tauto
  · intro hx;have:=hX hx;tauto

theorem pool_cards {t:ℕ} {X:Finset ℕ} (hX:X⊆host (n t)) :
    (D' t X).card+(B' t X).card+(U' t X).card=X.card := by
  have hDB:Disjoint (D' t X) (B' t X):=(B_D_dis t).symm.mono inter_subset_right inter_subset_right
  have hDU:Disjoint (D' t X) (U' t X):=(D_U_dis t).mono inter_subset_right inter_subset_right
  have hBU:Disjoint (B' t X) (U' t X):=(B_U_dis t).mono inter_subset_right inter_subset_right
  have h:=congrArg Finset.card (full_union hX)
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hDU,hBU⟩),card_union_of_disjoint hDB] at h

theorem AC_cards {t m:ℕ} (ht:0<t) (X:Finset ℕ):
    (A' t m X).card+(C' t m X).card=(D' t X).card := by
  have h:=congrArg Finset.card (D'_union (m:=m) ht X)
  have hdis:Disjoint (A' t m X) (C' t m X):=(A_C_dis t m).mono inter_subset_right inter_subset_right
  rwa [card_union_of_disjoint hdis] at h

theorem rem_card_lower {t m:ℕ} (ht:0<t) (X R:Finset ℕ):
    (D' t X).card≤((JA t m).biUnion (rem t X R)).card+(C' t m X).card+R.card := by
  rw [union_rem,show (JA t m).biUnion (cl t)=A t m from rfl,←show A' t m X=X∩A t m from rfl,card_sdiff,←AC_cards (m:=m) ht]
  have :=card_le_card (show R∩A' t m X⊆R from inter_subset_left)
  omega

theorem rem_C_cost_le {t m:ℕ} (X R:Finset ℕ):
    cost (JC t m) (rem t X R)≤(C' t m X).card:=by
  have h:=cost_le_card (JC t m) (rem t X R) (fun d _ e _ he=>(cf_disjoint he).mono sdiff_subset sdiff_subset)
  rw [union_rem,show (JC t m).biUnion (cl t)=C t m from rfl] at h
  exact h.trans (card_le_card sdiff_subset)

#print axioms full_union
#print axioms pool_cards
#print axioms AC_cards
#print axioms rem_card_lower
#print axioms rem_C_cost_le
end PrimarySelectedPools
