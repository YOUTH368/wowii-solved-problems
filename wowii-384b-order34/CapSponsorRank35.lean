import CapDefects36

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triangle_lower_of_bounded_defects (G : SimpleGraph V) (w : V) (S : Finset V) (B : Finset (Finset V))
    (hS : S ⊆ cutNbrs G w)
    (hBad : ∀ a b, a∈S → b∈S → a≠b → ¬ G.Adj a b → ({a,b} : Finset V)∈B) :
    S.card.choose 2-B.card ≤ triangleCount G w := by
  classical
  let Q := (S.powersetCard 2)\B
  have hle : S.card.choose 2-B.card ≤ Q.card := by
    change _ ≤ ((S.powersetCard 2)\B).card
    have hh := card_sdiff_add_card_inter (S.powersetCard 2) B
    have hle : ((S.powersetCard 2)∩B).card≤B.card := card_le_card inter_subset_right
    rw [card_powersetCard] at hh
    omega
  have hc : Q.card ≤ (triangleFamily G w).card := by
    apply card_le_card_of_injOn (insert w)
    · intro T hT
      obtain ⟨hT',hne⟩ := mem_sdiff.mp hT
      obtain ⟨htS,htc⟩ := mem_powersetCard.mp hT'
      have hwT : w ∉ T := fun h => G.irrefl (mem_cutNbrs.mp (hS (htS h)))
      have hClique : G.IsClique (↑T : Set V) := by
        intro a ha b hb hab
        by_contra hno
        have he : ({a,b} : Finset V) = T := by
          apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
          rw [htc,show ({a,b} : Finset V).card = 2 by simp [hab]]
        exact hne (he ▸ hBad a b (htS ha) (htS hb) hab hno)
      have hExt : G.IsClique (↑(insert w T) : Set V) := by
        intro a ha b hb hab
        change a ∈ insert w T at ha
        change b ∈ insert w T at hb
        rcases mem_insert.mp ha with haW | haT
        · subst a
          rcases mem_insert.mp hb with hbW | hbT
          · subst b
            exact (hab rfl).elim
          · exact mem_cutNbrs.mp (hS (htS hbT))
        · rcases mem_insert.mp hb with hbW | hbT
          · subst b
            exact (mem_cutNbrs.mp (hS (htS haT))).symm
          · exact hClique haT hbT hab
      exact mem_triangleFamily.mpr ⟨⟨hExt,by rw [card_insert_of_notMem hwT,htc]⟩,mem_insert_self _ _⟩
    · intro T hT U hU he
      have ht : w ∉ T := fun h => G.irrefl (mem_cutNbrs.mp (hS ((mem_powersetCard.mp (mem_sdiff.mp hT).1).1 h)))
      have hu : w ∉ U := fun h => G.irrefl (mem_cutNbrs.mp (hS ((mem_powersetCard.mp (mem_sdiff.mp hU).1).1 h)))
      calc
        T = (insert w T).erase w := (erase_insert ht).symm
        _ = (insert w U).erase w := congrArg (fun R : Finset V => R.erase w) he
        _ = U := erase_insert hu
  exact hle.trans (hc.trans_eq (triangleFamily_card G w))


/-- Every nondefective neighbor inherits all but the original number of
missing pairs in the center's closed neighborhood. -/
theorem capGoodNeighbor_triangle_lower (G : SimpleGraph V) (c w : V)
    (hw : w∈cutNbrs G c) (hgood : w∉capBadVertices G c) :
    (cutNbrs G c).card.choose 2-(capMissingPairs G c).card≤triangleCount G w := by
  classical
  let S := insert c ((cutNbrs G c).erase w)
  have hc : c∉(cutNbrs G c).erase w := fun h =>
    G.irrefl (mem_cutNbrs.mp (mem_erase.mp h).2)
  have hSc : S.card=(cutNbrs G c).card := by
    rw [card_insert_of_notMem hc,card_erase_of_mem hw]
    have hh := card_pos.mpr ⟨w,hw⟩
    omega
  have hS : S⊆cutNbrs G w := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_cutNbrs.mpr (mem_cutNbrs.mp hw).symm
    · exact (mem_insert.mp (capGoodNeighbors_link G c w hw hgood (mem_erase.mp hz).2)).resolve_left
        (mem_erase.mp hz).1
  rw [←hSc]
  apply triangle_lower_of_bounded_defects G w S (capMissingPairs G c) hS
  intro a b ha hb hab hNo
  rcases mem_insert.mp ha with rfl | ha'
  · rcases mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact (hNo (mem_cutNbrs.mp (mem_erase.mp hb').2)).elim
  · rcases mem_insert.mp hb with rfl | hb'
    · exact (hNo (mem_cutNbrs.mp (mem_erase.mp ha').2).symm).elim
    · exact pair_mem_capMissingPairs G c (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab hNo

#print axioms capGoodNeighbor_triangle_lower
theorem strictMono_fin_gap {n : ℕ} (f : Fin n → ℕ) (hm : StrictMono f)
    (i j : Fin n) (hij : i ≤ j) : f i+(j.val-i.val)≤f j := by
  have hRec (k : ℕ) (hk : i.val+k<n) : f i+k≤f ⟨i.val+k,hk⟩ := by
    induction k with
    | zero => simpa only [Nat.add_zero] using (le_refl (f i))
    | succ k ih =>
      have hk' : i.val+k<n := by omega
      have h := ih hk'
      have hlt : (⟨i.val+k,hk'⟩ : Fin n)<⟨i.val+(k+1),hk⟩ := Fin.lt_def.mpr (by change i.val + k < i.val + (k + 1); omega)
      have h' := hm hlt
      omega
  have he : i.val+(j.val-i.val)=j.val := by
    have h := Fin.le_def.mp hij
    omega
  have hf : (⟨i.val+(j.val-i.val),by rw [he]; exact j.isLt⟩ : Fin n)=j := Fin.ext he
  simpa only [hf] using hRec (j.val-i.val) (by rw [he]; exact j.isLt)

theorem capGoodNeighbor_rank_lower (G : SimpleGraph V) {n : ℕ} (e : Fin n → V)
    (hOrder : StrictMono (fun i => triangleCount G (e i))) (i j : Fin n)
    (he : e j∈cutNbrs G (e i)) (hg : e j∉capBadVertices G (e i)) :
    i.val-(capMissingPairs G (e i)).card≤j.val := by
  have hL := capGoodNeighbor_triangle_lower G (e i) (e j) he hg
  have hU := triangleCount_le_choose_cutNbrs G (e i)
  by_cases h : j ≤ i
  · have hGap := strictMono_fin_gap (fun a => triangleCount G (e a)) hOrder j i h
    change triangleCount G (e j)+(i.val-j.val)≤triangleCount G (e i) at hGap
    omega
  · have hhi : i.val≤j.val := (Fin.le_def.mp (le_of_lt (lt_of_not_ge h)))
    omega

#print axioms capGoodNeighbor_rank_lower
end Wowii384b.Kernel
