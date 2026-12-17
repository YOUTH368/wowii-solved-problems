import Single37Marginal

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem range_list_total (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

namespace Single37Setup
variable {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9} (a : Single37Setup G r j)

theorem at_center (i : Fin 35) : (r.e i).val∈a.C ↔ i.val=nearPickRank j := by
  by_cases h0 : j=0
  · subst j
    have h : i.val≠nearPickRank 0 := by
      have he : nearPickRank (0:Fin 9)=100 := by decide
      have hi := i.isLt
      omega
    simp [C,h]
  · obtain ⟨z,hz,he⟩ := a.q.hRank h0
    simp only [C,if_neg h0,mem_singleton,he,←hz]
    exact ⟨fun h => congrArg Fin.val (r.e.injective (Subtype.ext h)),
      fun h => congrArg (fun i => (r.e i).val) (Fin.ext h)⟩

theorem base_total :
    (∑ w ∈ a.P, nominalNumerator (nearPickP j) (a.dNom w) 21) +
      (∑ _w ∈ a.C, alwaysCenterNumerator (nearPickP j) (nearPickD j) 21) =
    nearPickFastBase r.upper r.near j := by
  classical
  let H := highVertices G
  let p := nearPickP j
  let f (w : V) := if w∈a.C then alwaysCenterNumerator p (nearPickD j) 21
    else nominalNumerator p (a.dNom w) 21
  have hU : a.P∪a.C=H := sdiff_union_of_subset a.C_sub
  have hP : ∑ w ∈ a.P,f w = ∑ w ∈ a.P,nominalNumerator p (a.dNom w) 21 :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w ∈ a.C,f w = ∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) 21 :=
    sum_congr rfl (fun _ h => if_pos h)
  have hA : (∑ w ∈ a.P,nominalNumerator p (a.dNom w) 21)+
      (∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) 21) = ∑ w ∈ H,f w := by
    rw [←hU,sum_union a.PC,hP,hC]
  change (∑ w ∈ a.P,nominalNumerator p (a.dNom w) 21)+
      (∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) 21) = _
  rw [hA,nearPickFastBase,range_list_total,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv r.e.symm
  intro w
  have hAt := a.at_center (r.e.symm w)
  have he := congrArg Subtype.val (r.e.apply_symm_apply w)
  rw [he] at hAt
  have hIdx : a.idx w.val=r.e.symm w := by
    unfold Single37Setup.idx
    rw [dif_pos (show w.val∈highVertices G from w.prop)]
  simp only [f,dNom,hIdx,hAt,fastAlwaysCenter_eq,fastNominal_eq]
  rfl

theorem score_total (hh : (highVertices G).card=35)
    (hNumeric :
      fastChoose (nearPickP j) 21*18 +
          nearPickLossCount j*nearBadLossFast (nearPickP j) (nearPickD j) <
        nearPickFastBase r.upper r.near j + nearPickFastLow j +
          nearPickGainCount j*nearGoodGainFast (nearPickP j) (nearPickD j)) :
    a.P.card.choose 21*18 < ∑ w ∈ a.P∪a.C∪a.L,a.score w := by
  classical
  let p := nearPickP j
  let g := nearGoodGainFast p (nearPickD j)
  let b := nearBadLossFast p (nearPickD j)
  let l := nearLeafGainFast j
  let X := ∑ w ∈ a.P,nominalNumerator p (a.dNom w) 21
  let Y := ∑ w ∈ a.C,alwaysCenterNumerator p (nearPickD j) 21
  let Z := if nearPickWeak j then 0 else (p-2).choose 21
  have hCount (S : Finset V) (hSP : S⊆a.P) (c : ℕ) :
      (∑ w ∈ a.P,if w∈S then c else 0)=S.card*c := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
    simp
  have hRoles : X+a.J.card*g+a.E.card*l≤
      (∑ w ∈ a.P,a.score w)+a.B.card*b := by
    have hComp (w : V) (hw : w∈a.P) :
        nominalNumerator p (a.dNom w) 21 + (if w∈a.J then g else 0) +
          (if w∈a.E then l else 0) ≤ a.score w+(if w∈a.B then b else 0) := by
      have hd := a.d_bounds w hw
      have hCase : j≠0 ∨ a.status w=0 := by
        by_cases h0 : j=0
        · right; simp [status,J,B,h0]
        · exact Or.inl h0
      have h := single37_role_le j (a.dNom w) (a.status w) (decide (w∈a.E)) hd.1 hd.2.1 hCase
      simpa only [p,g,b,l,score,if_pos hw,a.status1,a.status2,decide_eq_true_eq] using h
    have h := sum_le_sum hComp
    simp only [sum_add_distrib,hCount a.J a.J_sub,hCount a.B a.B_sub,hCount a.E a.E_sub] at h
    exact h
  have hc : (∑ w ∈ a.C,a.score w)=Y := by
    apply sum_congr rfl
    intro w hw
    have hn : w∉a.P := fun h => (Finset.disjoint_left.mp a.PC) h hw
    simp only [score,hn,hw,if_false,if_true,p]
  have hz : (∑ w ∈ a.L,a.score w)=Z := by
    cases hW : nearPickWeak j
    · rw [show a.L={a.x} by simp [L,hW],sum_singleton]
      have hxP : a.x∉a.P := fun h => a.hx (mem_sdiff.mp h).1
      have hxC : a.x∉a.C := fun h => a.hx (a.C_sub h)
      simp [score,Z,p,hxP,hxC,hW]
    · simp [L,Z,hW]
  have hl : nearPickFastLow j = Z+a.E.card*l := by
    cases hW : nearPickWeak j <;> simp [nearPickFastLow, E, Z, hW, fastChoose_eq,p,l]
  have hS : nearPickGainCount j*g≤a.J.card*g := Nat.mul_le_mul_right _ a.J_lower
  have hB : a.B.card*b ≤ nearPickLossCount j*b := Nat.mul_le_mul_right _ a.B_upper
  rw [fastChoose_eq,←a.base_total,hl] at hNumeric
  change p.choose 21*18+nearPickLossCount j*b <
    X+Y+(Z+a.E.card*l)+nearPickGainCount j*g at hNumeric
  rw [a.P_card hh,sum_union a.PCL,sum_union a.PC,hc,hz]
  change p.choose 21*18 < (∑ w ∈ a.P,a.score w)+Y+Z
  omega

theorem omission (a : Single37Setup G r j) (hh : (highVertices G).card=35)
    (hNumeric :
      fastChoose (nearPickP j) 21*18 +
          nearPickLossCount j*nearBadLossFast (nearPickP j) (nearPickD j) <
        nearPickFastBase r.upper r.near j + nearPickFastLow j +
          nearPickGainCount j*nearGoodGainFast (nearPickP j) (nearPickD j)) :
    ∃ T : Finset V, CanOmit G T ∧ 19≤T.card :=
  mixed_always_apply_marginals G a.P a.C a.L 21 18 a.score
    (by
      intro w hw x hx
      cases hW : nearPickWeak j
      · have h1 : w=a.x := by simpa [L,hW] using hw
        have h2 : x=a.x := by simpa [L,hW] using hx
        subst w; subst x
        exact fun h => G.irrefl (mem_cutNbrs.mp h)
      · simp [L,hW] at hw)
    (a.local_score hh) (a.score_total hh hNumeric)

end Single37Setup

theorem canonical_single37_branch (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=37) (ht : (countSet G).card=37) (hh : (highVertices G).card=35)
    (r : Near37Profile G) (hm : r.upper=true ∨ nearCode r.near≠112) :
    ∃ T : Finset V, CanOmit G T ∧ 19≤T.card := by
  classical
  have htimg : (Finset.univ.image (triangleCount G)).card = (Finset.univ : Finset V).card := by
    rw [card_univ,hn]
    exact ht
  have hi : Function.Injective (triangleCount G) := fun _ _ h =>
    Finset.injOn_of_card_image_eq htimg (mem_univ _) (mem_univ _) h
  obtain ⟨z,x,ell,u,v,_,huv,hz,hx,hell,_,_,_,hNz,hNx,_⟩ :=
    canonical_two_low_structure G hshape (by omega) hi
  have hx2 : (cutNbrs G x).card=2 := by rw [hNx]; simp [huv]
  obtain ⟨j,hj,hs⟩ := near37_single_choice_table r.upper r.near hm
  obtain ⟨q⟩ := exists_single37_choice G r j hj
  exact (Single37Setup.mk q z x ell hz hx hell hx2 hNz).omission hh hs

#print axioms canonical_single37_branch
end Wowii384b.Kernel
