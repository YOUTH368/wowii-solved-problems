import One34NearMarginal

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem range_list_total (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

namespace One34NearSetup
variable {G : SimpleGraph V} {r : One34Data G} {j : Fin 9} (a : One34NearSetup G r j)

theorem at_center (i : Fin (34)) : (r.e i).val∈a.C ↔ i.val=one34NearPickRank j := by
  by_cases h0 : j=0
  · subst j
    have h : i.val≠one34NearPickRank 0 := by
      have he : one34NearPickRank (0:Fin 9)=100 := by decide
      have hi := i.isLt
      omega
    simp [C,h]
  · obtain ⟨z,hz,he⟩ := a.q.index h0
    simp only [C,if_neg h0,mem_singleton,he,←hz]
    exact ⟨fun h => congrArg Fin.val (r.e.injective (Subtype.ext h)),
      fun h => congrArg (fun i => (r.e i).val) (Fin.ext h)⟩

theorem base_total (k : ℕ) :
    (∑ w ∈ a.P, nominalNumerator (near36P true j) (a.dNom w) k) +
      (∑ _w ∈ a.C, alwaysCenterNumerator (near36P true j) (nearPickD j) k) =
    one34NearBase a.m j k := by
  classical
  let H := highVertices G
  let p := near36P true j
  let f (w : V) := if w∈a.C then alwaysCenterNumerator p (nearPickD j) k
    else nominalNumerator p (a.dNom w) k
  have hU : a.P∪a.C=H := sdiff_union_of_subset a.C_sub
  have hP : ∑ w ∈ a.P,f w = ∑ w ∈ a.P,nominalNumerator p (a.dNom w) k :=
    sum_congr rfl (fun _ h => if_neg (mem_sdiff.mp h).2)
  have hC : ∑ w ∈ a.C,f w = ∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) k :=
    sum_congr rfl (fun _ h => if_pos h)
  have hA : (∑ w ∈ a.P,nominalNumerator p (a.dNom w) k)+
      (∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) k) = ∑ w ∈ H,f w := by
    rw [←hU,sum_union a.PC,hP,hC]
  change (∑ w ∈ a.P,nominalNumerator p (a.dNom w) k)+
      (∑ _w ∈ a.C,alwaysCenterNumerator p (nearPickD j) k) = _
  rw [hA,one34NearBase,range_list_total,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv r.e.symm
  intro w
  have hAt := a.at_center (r.e.symm w)
  have he := congrArg Subtype.val (r.e.apply_symm_apply w)
  rw [he] at hAt
  have hIdx : a.idx w.val=r.e.symm w := by
    unfold One34NearSetup.idx
    rw [dif_pos (show w.val∈highVertices G from w.prop)]
  simp only [f,dNom,hIdx,hAt,fastAlwaysCenter_eq,fastNominal_eq]
  rfl

theorem score_total (hh : (highVertices G).card=34) (k : ℕ)
    (hk : 18≤k ∧ k≤23) 
    (hNumeric :
      fastChoose (near36P true j) k*17 +
          near36LossCount j*near36Bad (near36P true j) (nearPickD j) k (near36Defect j) +
          (if a.m 6 ∧ 0<near36GainCount j then near36GoodExcess (near36P true j) (nearPickD j) k else 0) <
        one34NearBase a.m j k + (fastCapOne (near36P true j) 3 k-fastNominal (near36P true j) 3 k) +
          near36GainCount j*near36Good (near36P true j) (nearPickD j) k) :
    a.P.card.choose k*17 < ∑ w ∈ a.P∪a.C,a.score k w := by
  classical
  let p := near36P true j
  let g := near36Good p (nearPickD j) k
  let b := near36Bad p (nearPickD j) k (near36Defect j)
  let l := oneFixedNumerator p 3 k-nominalNumerator p 3 k
  let x := near36GoodExcess p (nearPickD j) k
  let D := a.J.filter (fun w => a.dNom w=10)
  let X := ∑ w ∈ a.P,nominalNumerator p (a.dNom w) k
  let Y := ∑ w ∈ a.C,alwaysCenterNumerator p (nearPickD j) k
  have hCount (S : Finset V) (hSP : S⊆a.P) (c : ℕ) :
      (∑ w ∈ a.P,if w∈S then c else 0)=S.card*c := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
    simp
  have hDP : D⊆a.P := (filter_subset _ _).trans a.J_sub
  have hDslots (w : V) (hw : w∈D) : (a.idx w).val=33 ∧ a.m 6=true := by
    have hn := one34_near_bounds a.m (a.idx w)
    have h10 : a.dNom w=10 := (mem_filter.mp hw).2
    exact hn.2.2 (by change 9<a.dNom w; omega)
  have hD1 : D.card≤1 := by
    apply card_le_one.mpr
    intro w hw z hz
    have he : a.idx w=a.idx z := Fin.ext ((hDslots _ hw).1.trans (hDslots _ hz).1.symm)
    have hW : w∈highVertices G := (mem_sdiff.mp (hDP hw)).1
    have hZ : z∈highVertices G := (mem_sdiff.mp (hDP hz)).1
    simp only [idx,dif_pos hW,dif_pos hZ] at he
    exact congrArg Subtype.val (r.e.symm.injective he)
  have hDX : D.card*x≤(if a.m 6 ∧ 0<near36GainCount j then x else 0) := by
    by_cases hD : D.Nonempty
    · obtain ⟨w,hw⟩ := hD
      have hB := (hDslots w hw).2
      have h0 : j≠0 := by
        intro he
        have hJ : w∈a.J := (mem_filter.mp hw).1
        simp [J,he] at hJ
      have hG : ∀ j : Fin 9, j≠0 → 0<near36GainCount j := by decide +kernel
      rw [if_pos ⟨hB,hG j h0⟩]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right x hD1
    · have he : D=∅ := not_nonempty_iff_eq_empty.mp hD
      simp [he]
  have hRoles : X+a.J.card*g+a.E.card*l≤
      (∑ w ∈ a.P,a.score k w)+a.B.card*b+D.card*x := by
    have hComp (w : V) (hw : w∈a.P) :
        nominalNumerator p (a.dNom w) k + (if w∈a.J then g else 0) +
          (if w∈a.E then l else 0) ≤ a.score k w+(if w∈a.B then b else 0)+
          (if w∈D then x else 0) := by
      have hd := a.d_bounds w hw
      have hCase : j≠0 ∨ a.status w=0 := by
        by_cases h0 : j=0
        · right; simp [status,J,B,h0]
        · exact Or.inl h0
      by_cases hE : w∈a.E
      · have he : w=(r.e 0).val := mem_singleton.mp hE
        subst w
        have h0 : a.status (r.e 0).val=0 := a.first_status
        have hnJ : (r.e 0).val∉a.J := fun h => (by decide : (0:Fin 3)≠1) (h0.symm.trans ((a.status1 _).mpr h))
        have hnB : (r.e 0).val∉a.B := fun h => (by decide : (0:Fin 3)≠2) (h0.symm.trans ((a.status2 _).mpr h))
        have hidx : a.idx (r.e 0).val=0 := by
          unfold idx
          rw [dif_pos (show (r.e 0).val∈highVertices G from (r.e 0).prop)]
          exact r.e.symm_apply_apply 0
        have hd : a.dNom (r.e 0).val=3 := by
          have hZ : ∀ m : NearMask, one34NearNom m 0=3 := by decide +kernel
          simp only [dNom,hidx,Fin.val_zero,hZ]
        have hcmp : nominalNumerator p 3 k≤oneFixedNumerator p 3 k := by
          have ht : ∀ j : Fin 9, ∀ u : Fin 6,
              fastNominal (near36P true j) 3 (u.val+18)≤fastCapOne (near36P true j) 3 (u.val+18) := by
            decide +kernel
          have hv := ht j ⟨k-18,by omega⟩
          rwa [show k-18+18=k by omega,fastNominal_eq,fastCapOne_eq] at hv
        have hX : nominalNumerator p 3 k+l=oneFixedNumerator p 3 k :=
          Nat.add_sub_of_le hcmp
        simp only [score,hw,if_true,hd,near36Role,h0,hE,hnJ,hnB,if_false,p,g,b,l,x,
          decide_true,show (0:Fin 3)≠1 by decide,false_and,or_true,near36Effective,
          show (0:Fin 3)≠2 by decide,Nat.add_zero,D,mem_filter,false_and]
        exact hX.le
      · have h := near36_role_le true j k (a.dNom w) (a.status w) false
          hk ⟨hd.1,hd.2.1⟩ hCase
        rw [score,if_pos hw,show decide (w∈a.E)=false from decide_eq_false hE]
        simpa only [p,g,b,l,x,a.status1,a.status2,hE,if_false,D,mem_filter,
          Bool.false_eq_true,Nat.add_zero] using h
    have h := sum_le_sum hComp
    simp only [sum_add_distrib,hCount a.J a.J_sub,hCount a.B a.B_sub,hCount a.E a.E_sub,hCount D hDP] at h
    exact h
  have hc : (∑ w ∈ a.C,a.score k w)=Y := by
    apply sum_congr rfl
    intro w hw
    have hn : w∉a.P := fun h => (Finset.disjoint_left.mp a.PC) h hw
    simp only [score,hn,hw,if_false,if_true,p]
  have hE : a.E.card=1 := card_singleton _
  rw [hE,Nat.one_mul] at hRoles
  have hS : near36GainCount j*g≤a.J.card*g := Nat.mul_le_mul_right _ a.J_lower
  have hB : a.B.card*b≤near36LossCount j*b := Nat.mul_le_mul_right _ a.B_upper
  rw [fastChoose_eq,←a.base_total k,fastCapOne_eq,fastNominal_eq] at hNumeric
  change p.choose k*17+near36LossCount j*b+
    (if a.m 6 ∧ 0<near36GainCount j then x else 0) <
    X+Y+l+near36GainCount j*g at hNumeric
  rw [a.P_card hh,sum_union a.PC,hc]
  change p.choose k*17<(∑ w ∈ a.P,a.score k w)+Y
  omega

theorem omission (a : One34NearSetup G r j) (hh : (highVertices G).card=34) (k : ℕ)
    (hk : 18≤k ∧ k≤23)
    (hNumeric :
      fastChoose (near36P true j) k*17 +
          near36LossCount j*near36Bad (near36P true j) (nearPickD j) k (near36Defect j) +
          (if a.m 6 ∧ 0<near36GainCount j then near36GoodExcess (near36P true j) (nearPickD j) k else 0) <
        one34NearBase a.m j k + (fastCapOne (near36P true j) 3 k-fastNominal (near36P true j) 3 k) +
          near36GainCount j*near36Good (near36P true j) (nearPickD j) k) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card :=
  mixed_always_apply_marginals G a.P a.C ∅ k 17 (a.score k) (by simp)
    (by simpa only [union_empty] using a.local_score hh k)
    (by simpa only [union_empty] using a.score_total hh k hk hNumeric)

end One34NearSetup

theorem one34_unsaturated_omission (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hh : (highVertices G).card=34) (r : One34Data G) (hm : caps39Code r.mask=63) :
    ∃ T : Finset V, CanOmit G T ∧ 18≤T.card := by
  classical
  obtain ⟨a⟩ := exists_one34_near_data G r hm
  have hn := one34_near_numeric a.m
  let j := pickOne34NearJ a.m
  let k := pickOne34NearK a.m
  obtain ⟨q⟩ := exists_one34_near_choice a j hn.1
  obtain ⟨z,hz,hzN⟩ := high_count_one_has_fixed_low G hshape (r.e 0).prop r.lowOne
  let d : One34NearSetup G r j :=
    ⟨q,z,a.m,a.degree,hn.2.1,hz,hzN,canonical_high_count_one_degree G hshape (r.e 0).prop r.lowOne⟩
  exact d.omission hh k hn.2.2.1 hn.2.2.2

#print axioms one34_unsaturated_omission
end Wowii384b.Kernel
