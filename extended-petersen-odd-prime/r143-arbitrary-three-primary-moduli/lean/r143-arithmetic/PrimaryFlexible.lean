/- SPDX-License-Identifier: MIT -/
import ThreeMClassAllocation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace PrimaryFlexible
open Finset ThreeMBlocks ThreeMAllocation

/-- Allocate any admissible number of compatible centres to a single gcd class. -/
theorem class_flexible (n d:ℕ) (Y Z:Finset ℕ)
    (hdis:Disjoint Y Z) (hY:∀a∈Y,n.gcd a=d)
    (hZ:∀v∈Z,v.Coprime d)
    (hmin:(Y.card+1)/2≤Z.card) (hmax:Z.card≤Y.card) :
    Partition n (Y∪Z) := by
  have h : Compatible n Y Z ∅ := by
    constructor
    · exact hdis
    · simp
    · simp
    · intro a ha b hb
      right; left
      refine ⟨a,b,fun he=>(disjoint_left.mp hdis ha) (he.symm ▸ hb),rfl,?_⟩
      rw [←Nat.gcd_assoc,hY a ha]
      exact (hZ b hb).symm.gcd_eq_one
    · simp
    · simp
    · intro a ha c hc b hb hac
      right; right; left
      exact ⟨b,a,c,d,fun he=>(disjoint_left.mp hdis.symm hb) (he.symm ▸ ha),
        fun he=>(disjoint_left.mp hdis.symm hb) (he.symm ▸ hc),hac,rfl,
        hY a ha,hY c hc,hZ b hb⟩
    · simp
    · simp
  have h1 : Y.card≤2*(Z.card+(∅:Finset ℕ).card) := by simp; omega
  have h2 : Z.card≤Y.card+(∅:Finset ℕ).card := by simpa using hmax
  simpa only [union_empty] using allocate_generic n Y Z ∅ h h1 h2

theorem family_flexible (n:ℕ) (J:Finset ℕ) (Y:ℕ→Finset ℕ) (D:ℕ→ℕ) (Z:Finset ℕ)
    (hdis:∀d∈J,∀e∈J,d≠e→Disjoint (Y d) (Y e))
    (hZdis:∀d∈J,Disjoint (Y d) Z)
    (hY:∀d∈J,∀a∈Y d,n.gcd a=D d)
    (hZ:∀d∈J,∀v∈Z,v.Coprime (D d))
    (hmin:(∑ d∈J,((Y d).card+1)/2)≤Z.card)
    (hmax:Z.card≤∑ d∈J,(Y d).card) :
    Partition n (J.biUnion Y∪Z) := by
  induction J using Finset.induction_on generalizing Z with
  | empty =>
      have hZe : Z=∅ := card_eq_zero.mp (by simpa using hmax)
      simpa [hZe] using partition_empty n
  | @insert d J hd ih =>
      let g := ∑ i∈J,((Y i).card+1)/2
      let c := ∑ i∈J,(Y i).card
      have hg : g≤c := by
        apply sum_le_sum
        intro i _
        omega
      have hmin' : ((Y d).card+1)/2+g≤Z.card := by simpa only [sum_insert hd] using hmin
      have hmax' : Z.card≤(Y d).card+c := by simpa only [sum_insert hd] using hmax
      let s := min (Y d).card (Z.card-g)
      have hslo : ((Y d).card+1)/2≤s := by dsimp [s]; omega
      have hshi : s≤(Y d).card := min_le_left _ _
      have hsZ : s≤Z.card := by dsimp [s]; omega
      have hrlo : g≤Z.card-s := by dsimp [s]; omega
      have hrhi : Z.card-s≤c := by dsimp [s]; omega
      obtain ⟨V,hV,hVc⟩ := exists_subset_card_eq hsZ
      let W := Z\V
      have hW : W⊆Z := sdiff_subset
      have hWc : W.card=Z.card-s := by rw [show W.card=Z.card-V.card from card_sdiff_of_subset hV,hVc]
      have hPd := class_flexible n (D d) (Y d) V
        ((hZdis d (mem_insert_self _ _)).mono Subset.rfl hV)
        (hY d (mem_insert_self _ _)) (fun v hv=>hZ d (mem_insert_self _ _) v (hV hv))
        (by rw [hVc];exact hslo) (by rw [hVc];exact hshi)
      have hPJ := ih W
        (fun i hi j hj hne=>hdis i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hne)
        (fun i hi=>(hZdis i (mem_insert_of_mem hi)).mono Subset.rfl hW)
        (fun i hi=>hY i (mem_insert_of_mem hi))
        (fun i hi v hv=>hZ i (mem_insert_of_mem hi) v (hW hv))
        (by rw [hWc];exact hrlo) (by rw [hWc];exact hrhi)
      have hsep : Disjoint (Y d∪V) (J.biUnion Y∪W) := by
        rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
        refine ⟨⟨?_,(hZdis d (mem_insert_self _ _)).mono Subset.rfl hW⟩,⟨?_,?_⟩⟩
        · rw [disjoint_left]
          intro x hx hx'
          obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx'
          exact disjoint_left.mp (hdis d (mem_insert_self _ _) i (mem_insert_of_mem hi)
            (fun he=>hd (he ▸ hi))) hx hxi
        · rw [disjoint_left]
          intro x hx hx'
          obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx'
          exact disjoint_left.mp (hZdis i (mem_insert_of_mem hi)) hxi (hV hx)
        · exact sdiff_disjoint.symm
      have he : (Y d∪V)∪(J.biUnion Y∪W)=(insert d J).biUnion Y∪Z := by
        rw [biUnion_insert]
        have hVW : V∪W=Z := union_sdiff_of_subset hV
        rw [←hVW]
        ext x
        simp only [mem_union]
        tauto
      exact he ▸ partition_union hPd hPJ hsep

theorem leftover (n:ℕ) (B U:Finset ℕ)
    (hdis:Disjoint B U) (hU:∀u∈U,n.Coprime u) (hc:B.card≤U.card) :
    Partition n (B∪U) := by
  have h : Compatible n ∅ B U := by
    constructor
    · simp
    · simp
    · exact hdis
    · simp
    · simp
    · intro b hb u hu
      exact ThreeMClassAllocation.pair_unit (fun he=>(disjoint_left.mp hdis hb) (he.symm ▸ hu)) (hU u hu)
    · simp
    · simp
    · intro u hu
      exact Or.inl ⟨u,rfl,hU u hu⟩
  have h1 : (∅:Finset ℕ).card≤2*(B.card+U.card) := by simp
  have h2 : B.card≤(∅:Finset ℕ).card+U.card := by simpa using hc
  simpa only [empty_union] using allocate_generic n ∅ B U h h1 h2

theorem allocatePureFamily (n:ℕ) (J:Finset ℕ) (Y:ℕ→Finset ℕ) (D:ℕ→ℕ)
    (B U:Finset ℕ)
    (hdis:∀d∈J,∀e∈J,d≠e→Disjoint (Y d) (Y e))
    (hBdis:∀d∈J,Disjoint (Y d) B) (hUdis:∀d∈J,Disjoint (Y d) U)
    (hBU:Disjoint B U)
    (hY:∀d∈J,∀a∈Y d,n.gcd a=D d)
    (hcentre:∀d∈J,∀v∈B∪U,v.Coprime (D d))
    (hU:∀u∈U,n.Coprime u)
    (hmin:(∑ d∈J,((Y d).card+1)/2)≤B.card+U.card)
    (hb:B.card≤(J.biUnion Y).card+U.card) :
    Partition n ((J.biUnion Y∪B)∪U) := by
  let g := ∑ d∈J,((Y d).card+1)/2
  let c := ∑ d∈J,(Y d).card
  have hgc : g≤c := by
    apply sum_le_sum
    intro d _
    omega
  have hcard : (J.biUnion Y).card=c := card_biUnion (fun d hd e he hne=>hdis d hd e he hne)
  let s := max g (B.card-U.card)
  have hslo : g≤s := le_max_left _ _
  have hsc : s≤c := by dsimp [s]; rw [hcard] at hb; omega
  have hsbu : s≤B.card+U.card := by dsimp [s]; omega
  let b := min s B.card
  have hbB : b≤B.card := min_le_right _ _
  have hbU : s-b≤U.card := by dsimp [b]; omega
  obtain ⟨V,hV,hVc⟩:=exists_subset_card_eq hbB
  obtain ⟨W,hW,hWc⟩:=exists_subset_card_eq hbU
  let Z := V∪W
  have hVW : Disjoint V W := hBU.mono hV hW
  have hZc : Z.card=s := by
    dsimp [Z]
    rw [card_union_of_disjoint hVW,hVc,hWc]
    dsimp [b]
    omega
  have hZ : Z⊆B∪U := union_subset_union hV hW
  have hP := family_flexible n J Y D Z hdis
    (fun d hd=>(disjoint_union_right.mpr ⟨hBdis d hd,hUdis d hd⟩).mono Subset.rfl hZ)
    hY (fun d hd v hv=>hcentre d hd v (hZ hv))
    (by rw [hZc];exact hslo) (by rw [hZc];exact hsc)
  let B' := B\V
  let U' := U\W
  have hB' : B'⊆B := sdiff_subset
  have hU' : U'⊆U := sdiff_subset
  have hrest : B'.card≤U'.card := by
    rw [show B'.card=B.card-b from (card_sdiff_of_subset hV).trans (by rw [hVc]),
        show U'.card=U.card-(s-b) from (card_sdiff_of_subset hW).trans (by rw [hWc])]
    have : B.card-U.card≤s := le_max_right _ _
    dsimp [b]
    omega
  have hR := leftover n B' U' (hBU.mono hB' hU') (fun u hu=>hU u (hU' hu)) hrest
  have hsep : Disjoint (J.biUnion Y∪Z) (B'∪U') := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact (disjoint_biUnion_left _ _ _).mpr (fun d hd=>(hBdis d hd).mono Subset.rfl hB')
    · exact (disjoint_biUnion_left _ _ _).mpr (fun d hd=>(hUdis d hd).mono Subset.rfl hU')
    · exact disjoint_union_left.mpr ⟨sdiff_disjoint.symm,hBU.symm.mono hW hB'⟩
    · exact disjoint_union_left.mpr ⟨hBU.mono hV hU',sdiff_disjoint.symm⟩
  have he : (J.biUnion Y∪Z)∪(B'∪U')=(J.biUnion Y∪B)∪U := by
    have hVB : V∪B'=B := union_sdiff_of_subset hV
    have hWU : W∪U'=U := union_sdiff_of_subset hW
    rw [←hVB,←hWU]
    ext x
    simp only [Z,mem_union]
    tauto
  exact he ▸ partition_union hP hR hsep

#print axioms class_flexible
#print axioms family_flexible
#print axioms leftover
#print axioms allocatePureFamily
end PrimaryFlexible
