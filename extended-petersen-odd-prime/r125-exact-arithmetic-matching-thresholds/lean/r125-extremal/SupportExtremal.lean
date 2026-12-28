/- SPDX-License-Identifier: MIT -/
import SupportFamily
import PrefixGap
namespace SupportFamily
open Finset BooleanMeasure
variable {n : ℕ}
def objective (q : Fin n → ℚ) (T : Family n) := mu q T + mu q (isolated T)

theorem isolated_disj {S : Cube n} (hn : S.Nonempty) : isolated (disj S) = conj S := by
  ext A
  simp only [isolated_mem,conj_mem,disj_mem]
  constructor
  · rintro ⟨_,h⟩ i hi
    by_contra hna
    exact h {i} ⟨i,hi,mem_singleton_self _⟩
      (disjoint_left.mpr (fun j hj hj' => hna ((mem_singleton.mp hj') ▸ hj)))
  · intro h
    obtain ⟨i,hi⟩:=hn
    refine ⟨⟨i,hi,h hi⟩,?_⟩
    intro B hb hd
    obtain ⟨j,hj,hjb⟩:= hb
    exact disjoint_left.mp hd (h hj) hjb

theorem obj_disj (q:Fin n→ℚ) {S:Cube n} (hS:S.Nonempty) :
    objective q (disj S)=1-andGap q (complementBias q) S := by
  rw [objective,isolated_disj hS,←dual_conj,mu_dual,mu_conj,mu_conj]
  simp [andGap,complementBias]
  ring

theorem prefix_nonempty {j:ℕ} (hj:0<j) (hjn:j≤n) :
    (initialSegment n j).Nonempty := by
  rw [←card_pos,prefix_card hjn]
  exact hj

theorem reduce_objective (q:Fin n→ℚ) (hq:∀i,0<q i∧q i<1/2)
    (hs:StrictAnti q) (hn:0<n) (T:Family n) (hT:∀A∈T,A.Nonempty) :
    ∃ j:ℕ, 0<j ∧ j≤n ∧
      objective q T ≤ 1-andGap q (complementBias q) (initialSegment n j) ∧
      (objective q T = 1-andGap q (complementBias q) (initialSegment n j) →
        T=disj (initialSegment n j)) := by
  have hq' := ordered_low (complementary_ordered q hq)
  by_cases hi : (isolated T).Nonempty
  · let I:=upward (isolated T)
    have hI : Intersecting I:=upward_intersecting (iso_intersecting T)
    have hN : I.Nonempty:=hi.mono (subset_upward _)
    have hP : I≠univ:=inter_proper hI
    have hU : Increasing I:=upward_inc _
    have ht : T ⊆ transversals I := by
      change T⊆transversals (upward (isolated T))
      rw [trans_upward]
      exact trans_cover _
    have he : isolated T⊆I:=subset_upward _
    have h1:=mu_mono q hq' ht
    have h2:=mu_mono q hq' he
    have hdual : mu q (transversals I)=1-mu (complementBias q) I:=by
      rw [trans_dual hU,mu_dual]
    obtain ⟨S,hS,hg,hEq⟩:=complementary_reduce q hq I hU hN hP
    have hp:=prefix_product_gap q hq hs S
    have hj:0<S.card:=card_pos.mpr hS
    have hjn:S.card≤n:=by simpa using card_le_univ S
    refine ⟨S.card,hj,hjn,?_,?_⟩
    · unfold objective
      rw [hdual] at h1
      unfold gap at hg
      linarith [hp.1]
    · intro hEqT
      have heq : andGap q (complementBias q) (initialSegment n S.card)=andGap q (complementBias q) S := by
        unfold objective at hEqT
        rw [hdual] at h1
        unfold gap at hg
        linarith [hp.1]
      have hgi : andGap q (complementBias q) S=gap q (complementBias q) I:=by
        unfold objective at hEqT
        rw [hdual] at h1
        unfold gap at hg ⊢
        linarith [hp.1]
      have hIt : I=conj S := by
        rcases hEq hgi with h|h
        · exact h
        · rw [h] at hI
          rw [h,disj_single_eq_conj hS (inter_disj_single hI)]
      have hT' : T=transversals I:=by
        by_contra hn'
        have hlt:=mu_strict q hq' (ssubset_of_subset_of_ne ht hn')
        rw [hdual] at hlt
        unfold objective at hEqT
        unfold gap at hgi
        linarith
      rw [hT',trans_dual hU,hIt,dual_conj]
      exact congrArg disj (hp.2 heq)
  · have hI : isolated T=∅:=not_nonempty_iff_eq_empty.mp hi
    let S:=initialSegment n n
    have hS:S=univ:=by
      ext i
      simp [S,initialSegment]
    have hSn:S.Nonempty:=prefix_nonempty hn (le_refl n)
    have hsub:T⊆disj S:=by
      intro A ha
      obtain ⟨i,hi⟩:=hT A ha
      exact (disj_mem _ _).mpr ⟨i,hS.symm ▸ mem_univ _,hi⟩
    have h1:=mu_mono q hq' hsub
    have h2 : 0 < mu q (conj S):=by
      have hne:(∅:Family n)⊂conj S:=empty_ssubset.mpr (conj_nonempty S)
      simpa only [mu_empty] using mu_strict q hq' hne
    have he:objective q T<1-andGap q (complementBias q) S:=by
      rw [←obj_disj q hSn,objective,objective,hI,mu_empty,isolated_disj hSn]
      linarith
    exact ⟨n,hn,le_refl _,he.le,fun h=>False.elim (he.ne h)⟩

#print axioms isolated_disj
#print axioms obj_disj
#print axioms prefix_nonempty
#print axioms reduce_objective
end SupportFamily
