/- SPDX-License-Identifier: MIT -/
import PrimarySelected
import ThreeMCapacity
namespace PrimarySelectionCapacity
open Finset ThreeMClassCount PrimaryInventory PrimarySelected

def eligible (t:ℕ) (X:Finset ℕ):Finset ℕ := (fullOdd t X).filter fun d=>7≤t/d

theorem quotient {t d:ℕ} (ht:0<t) (ho:Odd t) (h5:¬5∣t) (hd:d∈J t):
    d*(t/d)=t ∧ Odd (t/d) ∧ 1<t/d ∧ (t/d=3∨7≤t/d) := by
  obtain ⟨hdiv,hne,_⟩:=mem_J.mp hd
  obtain ⟨q,hq⟩:=hdiv
  have hd0:0<d:=by
    by_contra! h
    have he:d=0:=by omega
    simp [he,hq] at ht
  have hq1:1<q:=by
    by_contra! h
    have he:q=0∨q=1:=by omega
    rcases he with h|h
    · simp [h,hq] at ht
    · exact hne (by simpa [h] using hq.symm)
  have hqo:Odd q:=(Nat.odd_mul.mp (hq ▸ ho)).2
  have hq5:q≠5:=fun h=>h5 (hq ▸ (h.symm ▸ dvd_mul_left q d))
  have hdivq:t/d=q:=by rw [hq,Nat.mul_div_cancel_left _ hd0]
  rw [hdivq]
  obtain ⟨z,hz⟩:=hqo
  exact ⟨hq.symm,⟨z,hz⟩,hq1,by omega⟩

theorem eligible_bound {t:ℕ} (ht:0<t) (ho:Odd t) (h5:¬5∣t) (X:Finset ℕ) :
    (fullOdd t X).card≤(eligible t X).card+1 := by
  have hsub:eligible t X⊆fullOdd t X:=filter_subset _ _
  have hbad:((fullOdd t X)\eligible t X).card≤1:=by
    apply card_le_one.mpr
    intro d hd e he
    obtain ⟨hd,hnd⟩:=mem_sdiff.mp hd
    obtain ⟨he,hne⟩:=mem_sdiff.mp he
    have hdJ: d∈J t := (mem_filter.mp (mem_filter.mp hd).1).1
    have heJ: e∈J t := (mem_filter.mp (mem_filter.mp he).1).1
    obtain ⟨hdm,_,_,hdq⟩:=quotient ht ho h5 hdJ
    obtain ⟨hem,_,_,heq⟩:=quotient ht ho h5 heJ
    have hdq':t/d=3:=hdq.resolve_right (fun h=>hnd (mem_filter.mpr ⟨hd,h⟩))
    have heq':t/e=3:=heq.resolve_right (fun h=>hne (mem_filter.mpr ⟨he,h⟩))
    rw [hdq'] at hdm
    rw [heq'] at hem
    omega
  rw [card_sdiff_of_subset hsub] at hbad
  have:=card_le_card hsub
  omega

theorem host_Q_odd {t k:ℕ} (ht:0<t) (ho:Odd t) (hn:3*t=4*k+1) : Q t%2=1 := by
  have hh:=odd_sum_iff_odd_card_odd (s:=J t) (fun d=>(cl t d).card)
  simp only [Nat.odd_iff] at hh
  rw [←D_sum ht,ThreeMInventory.div3_card] at hh
  change t/2%2=1 ↔ (hostOdd t).card%2=1 at hh
  rw [selected_Q_eq ho ht] at hh
  exact hh.mp (by omega)

theorem choose_cross {t k:ℕ} (ht:0<t) (ho:Odd t) (h5:¬5∣t) (hn:3*t=4*k+1) (X:Finset ℕ):
    let c:=(D' t X).card
    let δ:=(D t).card-c
    let q:=(oddSel t X).card
    let l:=ThreeMCapacity.crossCount q δ
    2*l≤(eligible t X).card ∧ 2*l+1≤Q t ∧
    3*c+q≤2*k+2*l := by
  dsimp
  have hc:(D' t X).card≤(D t).card:=card_le_card inter_subset_right
  have hp:=parity_oddSel ht X
  have hmiss:=omitted_odd_bound ht X
  have hfull:=card_le_card (fullOdd_host t X)
  rw [selected_Q_eq ho ht] at hfull
  have hE:=eligible_bound ht ho h5 X
  have hQ:=host_Q_odd ht ho hn
  have hD:=ThreeMInventory.div3_card t
  change (D t).card=t/2 at hD
  unfold ThreeMCapacity.crossCount
  omega

#print axioms quotient
#print axioms eligible_bound
#print axioms host_Q_odd
#print axioms choose_cross
end PrimarySelectionCapacity
