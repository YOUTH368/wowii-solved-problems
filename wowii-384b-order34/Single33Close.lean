import Single33Marginal

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem range_list_total (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,sum_range_succ,ih]

namespace Single33Setup
variable {G : SimpleGraph V} {extra : Bool} {r : Near33Profile G extra} {j : Fin 9} (a : Single33Setup G r j)

theorem at_center (i : Fin (near33H extra)) : (r.e i).val∈a.C ↔ i.val=near33PickRank j := by
  by_cases h0 : j=0
  · subst j
    have h : i.val≠near33PickRank 0 := by
      have he : near33PickRank (0:Fin 9)=100 := by decide
      have hi := i.isLt
      have hH : near33H extra≤32 := by cases extra <;> decide
      omega
    simp [C,h]
  · obtain ⟨z,hz,he⟩ := a.q.index h0
    simp only [C,if_neg h0,mem_singleton,he,←hz]
    exact ⟨fun h => congrArg Fin.val (r.e.injective (Subtype.ext h)),
      fun h => congrArg (fun i => (r.e i).val) (Fin.ext h)⟩

theorem base_total (k : ℕ) :
    (∑ w ∈ a.P, nominalNumerator (near33P extra j) (a.dNom w) k) +
      (∑ _w ∈ a.C, alwaysCenterNumerator (near33P extra j) (nearPickD j) k) =
    near33Base extra r.upper r.near j k := by
  classical
  let H := highVertices G
  let p := near33P extra j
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
  rw [hA,near33Base,range_list_total,←Fin.sum_univ_eq_sum_range,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv r.e.symm
  intro w
  have hAt := a.at_center (r.e.symm w)
  have he := congrArg Subtype.val (r.e.apply_symm_apply w)
  rw [he] at hAt
  have hIdx : a.idx w.val=r.e.symm w := by
    unfold Single33Setup.idx
    rw [dif_pos (show w.val∈highVertices G from w.prop)]
  simp only [f,dNom,hIdx,hAt,fastAlwaysCenter_eq,fastNominal_eq]
  rfl

theorem score_total (hh : (highVertices G).card=near33H extra) (k : ℕ)
    (hk : 17≤k ∧ k≤19) (hHalf : near33P extra j-1≤2*k)
    (hNumeric :
      fastChoose (near33P extra j) k*16 +
          near33LossCount j*near33Bad (near33P extra j) (nearPickD j) k (near33Defect j) +
          (if r.near 6 ∧ 0<near33GainCount j then near33GoodExcess (near33P extra j) (nearPickD j) k else 0) <
        near33Base extra r.upper r.near j k + near33Low extra j k +
          near33GainCount j*near33Good (near33P extra j) (nearPickD j) k) :
    a.P.card.choose k*16 < ∑ w ∈ a.P∪a.C∪a.L,a.score k w := by
  classical
  let p := near33P extra j
  let g := near33Good p (nearPickD j) k
  let b := near33Bad p (nearPickD j) k (near33Defect j)
  let l := near33Leaf p k j
  let x := near33GoodExcess p (nearPickD j) k
  let D := a.J.filter (fun w => a.dNom w=10)
  let X := ∑ w ∈ a.P,nominalNumerator p (a.dNom w) k
  let Y := ∑ w ∈ a.C,alwaysCenterNumerator p (nearPickD j) k
  let Z := a.L1.card*(p-2).choose k+a.L2.card*(p-1).choose k
  let Z' := if nearPickWeak j then 0 else (34-near33H extra)*(p-2).choose k
  have hCount (S : Finset V) (hSP : S⊆a.P) (c : ℕ) :
      (∑ w ∈ a.P,if w∈S then c else 0)=S.card*c := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hSP]
    simp
  have hDP : D⊆a.P := (filter_subset _ _).trans a.J_sub
  have hDslots (w : V) (hw : w∈D) : (a.idx w).val=30 ∧ r.near 6=true := by
    have hH : near33H extra≤32 := by cases extra <;> decide
    have hn := near33_nominal_exception r.upper r.near ⟨(a.idx w).val,(a.idx w).isLt.trans_le hH⟩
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
  have hDX : D.card*x≤(if r.near 6 ∧ 0<near33GainCount j then x else 0) := by
    by_cases hD : D.Nonempty
    · obtain ⟨w,hw⟩ := hD
      have hB := (hDslots w hw).2
      have h0 : j≠0 := by
        intro he
        have hJ : w∈a.J := (mem_filter.mp hw).1
        simp [J,he] at hJ
      have hG : ∀ j : Fin 9, j≠0 → 0<near33GainCount j := by decide +kernel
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
      have h := near33_role_le extra j k (a.dNom w) (a.status w) (decide (w∈a.E))
        hk ⟨hd.1,hd.2.1⟩ hCase
      simpa only [p,g,b,l,x,score,if_pos hw,a.status1,a.status2,decide_eq_true_eq,D,mem_filter] using h
    have h := sum_le_sum hComp
    simp only [sum_add_distrib,hCount a.J a.J_sub,hCount a.B a.B_sub,hCount a.E a.E_sub,hCount D hDP] at h
    exact h
  have hc : (∑ w ∈ a.C,a.score k w)=Y := by
    apply sum_congr rfl
    intro w hw
    have hn : w∉a.P := fun h => (Finset.disjoint_left.mp a.PC) h hw
    simp only [score,hn,hw,if_false,if_true,p]
  have hz : (∑ w ∈ a.L,a.score k w)=Z := by
    have hp := a.P_card hh
    have hNP (w : V) (hw : w∈a.L) : w∉a.P := fun h => a.LH w hw (mem_sdiff.mp h).1
    have hNC (w : V) (hw : w∈a.L) : w∉a.C := fun h => a.LH w hw (a.C_sub h)
    have h := alwaysLow_sum_formula a.P a.L1 a.L2 k (a.score k) a.LDisjoint
      (fun w hw => by
        have he : w∈a.L := mem_union_left _ hw
        simp only [score,hNP w he,hNC w he,hw,if_false,if_true,hp])
      (fun w hw => by
        have he : w∈a.L := mem_union_right _ hw
        have hn : w∉a.L1 := fun h => (Finset.disjoint_left.mp a.LDisjoint) h hw
        simp only [score,hNP w he,hNC w he,hn,if_false,hp])
    rw [hp] at h
    exact h
  have hz' : Z'≤Z := by
    cases hW : nearPickWeak j
    · have hL : 34-near33H extra≤a.L1.card+2*a.L2.card := by
        simpa only [L1,L2,hW,Bool.false_eq_true,if_false] using a.hCover
      have hPbig : 30≤p := by
        cases extra <;> by_cases h0 : j=0 <;> simp [p,near33P,near33H,h0]
      have hPair := pair_bonus_dominates p k (by omega) hHalf
      simp only [Z',hW,Bool.false_eq_true,if_false]
      calc
        _ ≤ (a.L1.card+2*a.L2.card)*(p-2).choose k := Nat.mul_le_mul_right _ hL
        _ = a.L1.card*(p-2).choose k + a.L2.card*(2*(p-2).choose k) := by
          rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
        _ ≤ Z := Nat.add_le_add_left (Nat.mul_le_mul_left _ hPair) _
    · simp [Z',hW]
  have hl : near33Low extra j k=Z'+a.E.card*l := by
    cases hW : nearPickWeak j <;> simp [near33Low,E,Z',hW,fastChoose_eq,p,l]
  have hS : near33GainCount j*g≤a.J.card*g := Nat.mul_le_mul_right _ a.J_lower
  have hB : a.B.card*b≤near33LossCount j*b := Nat.mul_le_mul_right _ a.B_upper
  rw [fastChoose_eq,←a.base_total k,hl] at hNumeric
  change p.choose k*16+near33LossCount j*b+
    (if r.near 6 ∧ 0<near33GainCount j then x else 0) <
    X+Y+(Z'+a.E.card*l)+near33GainCount j*g at hNumeric
  rw [a.P_card hh,sum_union a.PCL,sum_union a.PC,hc,hz]
  change p.choose k*16<(∑ w ∈ a.P,a.score k w)+Y+Z
  omega

theorem omission (a : Single33Setup G r j) (hh : (highVertices G).card=near33H extra) (k : ℕ)
    (hk : 17≤k ∧ k≤19) (hHalf : near33P extra j-1≤2*k)
    (hNumeric :
      fastChoose (near33P extra j) k*16 +
          near33LossCount j*near33Bad (near33P extra j) (nearPickD j) k (near33Defect j) +
          (if r.near 6 ∧ 0<near33GainCount j then near33GoodExcess (near33P extra j) (nearPickD j) k else 0) <
        near33Base extra r.upper r.near j k + near33Low extra j k +
          near33GainCount j*near33Good (near33P extra j) (nearPickD j) k) :
    ∃ T : Finset V, CanOmit G T ∧ 17≤T.card :=
  mixed_always_apply_marginals G a.P a.C a.L k 16 (a.score k) a.LInd
    (a.local_score hh k) (a.score_total hh k hk hHalf hNumeric)

end Single33Setup

theorem canonical_single33_branch (G : SimpleGraph V) (hc : G.Connected) (hshape : CanonicalShape G)
    (hn : Fintype.card V=35) {extra : Bool} (hh : (highVertices G).card=near33H extra)
    (r : Near33Profile G extra)
    (z ell : V) (hz0 : triangleCount G z=0) (hell : 0<triangleCount G ell) (hze : G.Adj z ell)
    (hzN : ∀ w, G.Adj z w ↔ w=ell) :
    ∃ T : Finset V, CanOmit G T ∧ 17≤T.card := by
  classical
  obtain ⟨hZ,hEll⟩ := canonical_leaf_support G hz0 hell hze hzN
  have hZnb : cutNbrs G z={ell} := by
    ext w
    rw [mem_cutNbrs,mem_singleton,hzN]
  obtain ⟨A1,A2,h12,hHL,hI,hL,h1,h2,hC⟩ := exists_low_cover_of_canonical G hc (by omega) hshape
  have hC' : 34-near33H extra≤A1.card+2*A2.card := by
    rw [hn,hh] at hC
    omega
  let j := near33PickJ extra r.upper r.near
  let k := near33PickK extra r.upper r.near
  obtain ⟨q⟩ := exists_single33_choice G r j (near33SingleScores extra r.upper r.near).1
  let a : Single33Setup G r j := ⟨q,z,A1,A2,ell,hZ,h12,hHL,hI,hL,h1,h2,hC',hEll,hZnb⟩
  exact a.omission hh k (near33_picker_bounds extra r.upper r.near)
    (near33SingleScores extra r.upper r.near).2.1 (near33SingleScores extra r.upper r.near).2.2

#print axioms canonical_single33_branch
end Wowii384b.Kernel
