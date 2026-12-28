/- SPDX-License-Identifier: MIT -/
import ThreeMAllocation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ThreeMClassAllocation
open Finset ThreeMBlocks ThreeMAllocation

theorem pair_unit {n a u : ℕ} (hne : a≠u) (hu : n.Coprime u) :
    GoodBlock n {a,u} := by
  right; left
  refine ⟨a,u,hne,rfl,?_⟩
  rw [Nat.gcd_left_comm,hu.gcd_eq_one,Nat.gcd_one_right]

theorem triple_unit {n d a b u : ℕ} (ha : n.gcd a=d) (hb : n.gcd b=d)
    (hu : n.Coprime u) (hua : u≠a) (hub : u≠b) (hab : a≠b) :
    GoodBlock n {u,a,b} := by
  right; right; left
  refine ⟨u,a,b,d,hua,hub,hab,rfl,ha,hb,?_⟩
  have hd : d∣n := ha ▸ Nat.gcd_dvd_left n a
  exact hu.symm.coprime_dvd_right hd

/-- Pair consecutive class vertices arbitrarily, assigning one unit centre
to each pair and to a last singleton if the class size is odd. -/
theorem allocateClass (n d : ℕ) (Y U : Finset ℕ)
    (hdis : Disjoint Y U) (hY : ∀x∈Y,n.gcd x=d)
    (hU : ∀u∈U,n.Coprime u) (hc : U.card=(Y.card+1)/2) :
    Partition n (Y∪U) := by
  have h : Compatible n Y ∅ U := by
    constructor
    · simp
    · exact hdis
    · simp
    · simp
    · intro a ha u hu
      exact pair_unit (fun he => disjoint_left.mp hdis ha (he.symm ▸ hu)) (hU u hu)
    · simp
    · simp
    · intro a ha b hb u hu hab
      exact triple_unit (hY a ha) (hY b hb) (hU u hu)
        (fun he => disjoint_left.mp hdis ha (he ▸ hu))
        (fun he => disjoint_left.mp hdis hb (he ▸ hu)) hab
    · intro u hu
      exact Or.inl ⟨u,rfl,hU u hu⟩
  have h1 : Y.card ≤ 2*((∅ : Finset ℕ).card+U.card) := by simp; omega
  have h2 : (∅ : Finset ℕ).card ≤ Y.card+U.card := by simp
  simpa only [union_empty] using allocate_generic n Y ∅ U h h1 h2

theorem allocateFamily (n : ℕ) (J : Finset ℕ) (Y : ℕ→Finset ℕ) (D : ℕ→ℕ)
    (U : Finset ℕ)
    (hdis : ∀ d∈J,∀ e∈J,d≠e→Disjoint (Y d) (Y e))
    (hUdis : ∀ d∈J,Disjoint (Y d) U)
    (hY : ∀ d∈J,∀ x∈Y d,n.gcd x=D d) (hU : ∀u∈U,n.Coprime u)
    (hc : U.card=∑ d∈J,((Y d).card+1)/2) :
    Partition n (J.biUnion Y∪U) := by
  induction J using Finset.induction_on generalizing U with
  | empty =>
      have hU0 : U=∅:=card_eq_zero.mp (by simpa using hc)
      simp only [hU0,biUnion_empty,union_empty]
      exact partition_empty n
  | @insert d J hd ih =>
      have hdc : ((Y d).card+1)/2≤U.card := by rw [hc,sum_insert hd];omega
      obtain ⟨V,hV,hVc⟩:=exists_subset_card_eq hdc
      let W := U\V
      have hW : W⊆U := sdiff_subset
      have hWc : W.card=∑ i∈J,((Y i).card+1)/2 := by
        rw [show W.card=U.card-V.card from card_sdiff_of_subset hV,hVc,hc,sum_insert hd]
        omega
      have hPd := allocateClass n (D d) (Y d) V
        ((hUdis d (mem_insert_self _ _)).mono Subset.rfl hV)
        (hY d (mem_insert_self _ _)) (fun u hu=>hU u (hV hu)) hVc
      have hPJ := ih W
        (fun i hi j hj hne=>hdis i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
        (fun i hi => (hUdis i (mem_insert_of_mem hi)).mono Subset.rfl hW)
        (fun i hi=>hY i (mem_insert_of_mem hi)) (fun u hu=>hU u (hW hu)) hWc
      have hsep : Disjoint (Y d∪V) (J.biUnion Y∪W) := by
        rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
        refine ⟨⟨?_,(hUdis d (mem_insert_self _ _)).mono Subset.rfl hW⟩,⟨?_,?_⟩⟩
        · rw [disjoint_left]
          intro x hx hx'
          obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx'
          exact disjoint_left.mp (hdis d (mem_insert_self _ _) i (mem_insert_of_mem hi)
            (fun he=>hd (he ▸ hi))) hx hxi
        · rw [disjoint_left]
          intro x hx hx'
          obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx'
          exact disjoint_left.mp (hUdis i (mem_insert_of_mem hi)) hxi (hV hx)
        · exact sdiff_disjoint.symm
      have he : (Y d∪V)∪(J.biUnion Y∪W)=(insert d J).biUnion Y∪U := by
        rw [biUnion_insert]
        have hVW : V∪W=U := union_sdiff_of_subset hV
        rw [← hVW]
        ext x
        simp only [mem_union]
        tauto
      exact he ▸ partition_union hPd hPJ hsep

#print axioms pair_unit
#print axioms triple_unit
#print axioms allocateClass
#print axioms allocateFamily
end ThreeMClassAllocation
