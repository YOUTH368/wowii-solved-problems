/- SPDX-License-Identifier: MIT -/
import PrimaryAssemblyCounts
import PrimaryComposition
import PrimaryCrossAllocation
import PrimaryFlexible
import ThreeMClassAllocation
namespace PrimaryPartition
open Finset ThreeMClassCount PrimaryInventory PrimarySelected PrimaryRemaining PrimarySelectedPools
open PrimarySelectionCapacity PrimaryAssemblyCounts PrimaryBlocks

theorem partition {r m k:ℕ} (X:Finset ℕ)
    (hm:0<m) (ho:Odd m) (h3:¬3∣m)
    (hn:3*(3^r*m)=4*k+1) (hF:4*m<5*m.totient)
    (hQ:m=1∨4*(3^r*m)+4*Q (3^r*m)≤5*(3^r*m.totient)+4)
    (hX:X⊆host (3*(3^r*m))) (hcard:X.card=k):
    Partition (3*(3^r*m)) X := by
  let t:=3^r*m
  have ht:0<t:=Nat.mul_pos (Nat.pow_pos (by decide :0<3)) hm
  have hot:Odd t:=Nat.odd_mul.mpr ⟨(by decide :Odd 3).pow,ho⟩
  have h5:¬5∣t:=nofive (ThreeMCross.nofive hF)
  change 3*t=4*k+1 at hn
  change X⊆host (n t) at hX
  let l:=ThreeMCapacity.crossCount (oddSel t X).card ((D t).card-(D' t X).card)
  obtain ⟨hE,hl,hG⟩:=choose_cross ht hot h5 hn X
  change 2*l≤(eligible t X).card at hE
  change 2*l+1≤Q t at hl
  change 3*(D' t X).card+(oddSel t X).card≤2*k+2*l at hG
  have hcardE:2*l≤(oddSel t X).card:=hE.trans (card_le_card ((filter_subset _ _).trans (fullOdd_sub t X)))
  obtain ⟨S,hS,hSc⟩:=exists_subset_card_eq hE
  have hSfull:S⊆fullOdd t X:=hS.trans (filter_subset _ _)
  have hSodd:S⊆oddSel t X:=hSfull.trans (fullOdd_sub t X)
  have hSJ:S⊆J t:=hSodd.trans (filter_subset _ _)
  have hU0:l≤(U' t X).card:=by
    by_cases he:m=1
    · have hB0:(B' t X).card=0:=by
        have hh:B t=∅:=by rw [show t=3^r*1 by simp [t,he]];exact pure_B_empty r
        simp [B',hh]
      have hp:=pool_cards hX
      rw [hcard,hB0] at hp
      have hD:=ThreeMInventory.div3_card t
      change (D t).card=t/2 at hD
      have hc:(D' t X).card≤(D t).card:=card_le_card inter_subset_right
      have hq:=oddSel_le_D ht X
      omega
    · exact mixed_units (by omega) ho h3 hn (hQ.resolve_left he) hX hcard l 0 hl (by omega)
  obtain ⟨W,hW,hWc⟩:=exists_subset_card_eq hU0
  have hu:∀u∈U' t X,(n t).Coprime u:=fun u h=>(mem_filter.mp (mem_inter.mp h).2).2
  have hWs:∀u∈W,(n t).Coprime u:=fun u h=>hu u (hW h)
  obtain ⟨R,hR,hRcl,hCross⟩:=PrimaryCrossAllocation.allocateCross X S W ht hot hSfull
    (fun d hd=>(mem_filter.mp (hS hd)).2) hWs (by omega)
  have hRc:R.card=2*l:=(R_card ht hR hSJ hRcl).trans hSc
  let g:=cost (JC t m) (rem t X R)
  have hgC:=C_cost_bound t m X R hot ht
  change 2*g≤(C t m).card+Q t at hgC
  have hGrem:=remaining_cost ht hSodd hRcl
  rw [←rem_split (m:=m) X R,hSc] at hGrem
  have hUtot:l+g≤(U' t X).card:=by
    by_cases he:m=1
    · have hC0:C t m=∅:=by rw [show t=3^r*1 by simp [t,he],he];exact pure_C_empty r
      have hg0:g=0:=by
        have hg' :=rem_C_cost_le (t:=t) (m:=m) X R
        change g≤(C' t m X).card at hg'
        simp [C',hC0] at hg'
        omega
      omega
    · exact mixed_units (by omega) ho h3 hn (hQ.resolve_left he) hX hcard l g hl hgC
  let U0:Finset ℕ:=U' t X\W
  have hU0c:U0.card=(U' t X).card-l:=by rw [show U0.card=_ from card_sdiff_of_subset hW,hWc]
  obtain ⟨V,hV,hVc⟩:=exists_subset_card_eq (show g≤U0.card by omega)
  let Z:=U0\V
  have hZc:Z.card=(U' t X).card-l-g:=by rw [show Z.card=_ from card_sdiff_of_subset hV,hVc,hU0c]
  have hVsub:V⊆U' t X:=hV.trans sdiff_subset
  have hZsub:Z⊆U' t X:=sdiff_subset.trans sdiff_subset
  have hclass:∀d∈J t,rem t X R d⊆D' t X:=fun d hd=>sdiff_subset.trans (PrimaryCrossAllocation.cf_subD' hd)
  have hdis:∀d∈J t,∀e∈J t,d≠e→Disjoint (rem t X R d) (rem t X R e):=fun d _ e _ he=>
    (cf_disjoint he).mono sdiff_subset sdiff_subset
  have hgcd:∀d∈J t,∀a∈rem t X R d,(n t).gcd a=3*d:=fun d _ a h=>(mem_filter.mp (mem_inter.mp (mem_sdiff.mp h).1).2).2
  have hDC:∀d∈J t,Disjoint (rem t X R d) (U' t X):=fun d hd=>
    (D_U_dis t).mono ((hclass d hd).trans inter_subset_right) inter_subset_right
  have hDB:∀d∈J t,Disjoint (rem t X R d) (B' t X):=fun d hd=>
    (B_D_dis t).symm.mono ((hclass d hd).trans inter_subset_right) inter_subset_right
  have hA_J:JA t m⊆J t:=filter_subset _ _
  have hC_J:JC t m⊆J t:=filter_subset _ _
  have hCpart :=ThreeMClassAllocation.allocateFamily (n t) (JC t m) (rem t X R) (fun d=>3*d) V
    (fun d hd e he hne=>hdis d (hC_J hd) e (hC_J he) hne)
    (fun d hd=>(hDC d (hC_J hd)).mono Subset.rfl hVsub)
    (fun d hd=>hgcd d (hC_J hd)) (fun u h=>hu u (hVsub h)) hVc
  have hp:=pool_cards hX
  rw [hcard] at hp
  have hMin:cost (JA t m) (rem t X R)≤(B' t X).card+Z.card:=by
    change cost (JA t m) (rem t X R)+g+2*l=((D' t X).card+(oddSel t X).card)/2 at hGrem
    rw [hZc]
    omega
  have hBleft:(B' t X).card≤((JA t m).biUnion (rem t X R)).card+Z.card:=by
    rw [hZc]
    by_cases he:m=1
    · have hB0:B t=∅:=by rw [show t=3^r*1 by simp [t,he]];exact pure_B_empty r
      simp [B',hB0]
    · exact mixed_residualB (by omega) ho h3 hn (hQ.resolve_left he) hX hcard l g hl hRc rfl hUtot
  have hBU:Disjoint (B' t X) Z:=(B_U_dis t).mono inter_subset_right (hZsub.trans inter_subset_right)
  have hcentre:∀d∈JA t m,∀v∈B' t X∪Z,v.Coprime (3*d):=by
    intro d hd v hv
    have hnv:¬3∣v:=by
      rcases mem_union.mp hv with hv|hv
      · exact B_non3 (mem_inter.mp hv).2
      · intro h3v
        have hgd:=Nat.dvd_gcd (dvd_mul_right 3 t) h3v
        change 3∣(n t).gcd v at hgd
        rw [(hu v (hZsub hv)).gcd_eq_one] at hgd
        omega
    exact (gcd_class_A (r:=r) (m:=m) hnv hd).symm
  have hApart:=PrimaryFlexible.allocatePureFamily (n t) (JA t m) (rem t X R) (fun d=>3*d)
    (B' t X) Z
    (fun d hd e he hne=>hdis d (hA_J hd) e (hA_J he) hne)
    (fun d hd=>hDB d (hA_J hd))
    (fun d hd=>(hDC d (hA_J hd)).mono Subset.rfl hZsub)
    hBU (fun d hd=>hgcd d (hA_J hd)) hcentre (fun u h=>hu u (hZsub h)) hMin hBleft
  exact PrimaryComposition.combine ht hX hR hW hV rfl hCross (lift_old hCpart) (lift_old hApart)

theorem mixed_partition {r m k:ℕ} (X:Finset ℕ)
    (hm:1<m) (ho:Odd m) (h3:¬3∣m) (hn:3*(3^r*m)=4*k+1)
    (hF:4*m<5*m.totient) (hQ:4*(3^r*m)+4*Q (3^r*m)≤5*(3^r*m.totient)+4)
    (hX:X⊆host (3*(3^r*m))) (hcard:X.card=k) :
    Partition (3*(3^r*m)) X := partition X (by omega) ho h3 hn hF (Or.inr hQ) hX hcard

theorem pure_partition {r k:ℕ} (X:Finset ℕ)
    (hn:3*(3^r)=4*k+1) (hX:X⊆host (3*(3^r))) (hcard:X.card=k):
    Partition (3*(3^r)) X := by
  simpa only [Nat.mul_one] using partition (r:=r) (m:=1) X (by decide) (by decide) (by decide)
    (by simpa only [Nat.mul_one] using hn) (by decide) (Or.inl rfl) (by simpa only [Nat.mul_one] using hX) hcard

#print axioms partition
#print axioms mixed_partition
#print axioms pure_partition
end PrimaryPartition
