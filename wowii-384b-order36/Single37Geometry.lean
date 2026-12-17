import Near37Profile

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Single37Choice (G : SimpleGraph V) (r : Near37Profile G) (j : Fin 9) where
  c : V
  B : Finset V
  hHigh : c∈highVertices G
  hBadSub : B⊆cutNbrs G c
  hBadSize : B.card≤nearPickLossCount j
  hBadTwo : B.card=0 ∨ B.card=2
  hBad : j≠0 → ∀ a b, a∈cutNbrs G c → b∈cutNbrs G c → a≠b → ¬G.Adj a b → {a,b}=B
  hRank : j≠0 → ∃ i : Fin 35, i.val=nearPickRank j ∧ c=(r.e i).val
  hDegree : j≠0 → (cutNbrs G c).card=nearPickD j

theorem exists_single37_choice (G : SimpleGraph V) (r : Near37Profile G) (j : Fin 9)
    (hj : nearPickAllowed r.upper r.near j) :
    Nonempty (Single37Choice G r j) := by
  classical
  by_cases h0 : j=0
  · subst j
    exact ⟨⟨(r.e 0).val,∅,(r.e 0).prop,empty_subset _,by simp,Or.inl card_empty,
      fun h => (h rfl).elim,fun h => (h rfl).elim,fun h => (h rfl).elim⟩⟩
  rcases hj with h | ⟨h,hu⟩ | ⟨i,hi,hm⟩
  · exact (h0 h).elim
  · subst j
    let c := (r.e 1).val
    have hc := r.cap hu
    refine ⟨⟨c,∅,(r.e 1).prop,empty_subset _,by simp,Or.inl card_empty,?_,?_,?_⟩⟩
    · intro _ a b ha hb hab hn
      exact (hn (hc.2 (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab)).elim
    · exact fun _ => ⟨1,by decide,rfl⟩
    · exact fun _ => hc.1
  · let ii : Fin 35 := ⟨nearRank i,(nearRank_info i).1⟩
    let c := (r.e ii).val
    have hGeo := r.nearCenters i hm
    change (cutNbrs G c).card=i.val+3 ∧ (cutNbrs G c).card.choose 2≤triangleCount G c+1 at hGeo
    obtain ⟨B,hB,hSz,hBad⟩ := nearCap_bad_set G c hGeo.2
    have hj1 : j≠1 := fun h => by rw [h] at hi; have : (1 : Fin 9).val=1 := rfl; omega
    have hI : (⟨j.val-2,by have := j.isLt; omega⟩ : Fin 7)=i := Fin.ext (by change j.val-2=i.val; omega)
    have hR : nearPickRank j=nearRank i := by simp only [nearPickRank,h0,hj1,if_false,hI]
    have hD : nearPickD j=i.val+3 := by unfold nearPickD; rw [if_neg h0,if_neg hj1,hi]
    have hB' : B.card≤nearPickLossCount j := by
      rw [nearPickLossCount,if_pos (by omega)]
      rcases hSz with h | h <;> simp [h]
    exact ⟨⟨c,B,(r.e ii).prop,hB,hB',hSz,fun _ => hBad,fun _ => ⟨ii,hR.symm,rfl⟩,fun _ =>
      hGeo.1.trans hD.symm⟩⟩

theorem Single37Choice.good_bounds {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (q : Single37Choice G r j) (h0 : j≠0) {w : V} (hw : w∈cutNbrs G q.c\q.B) :
    (cutNbrs G q.c).card ≤ (cutNbrs G w).card ∧
      cutNbrs G q.c ⊆ insert w (cutNbrs G w) :=
  ⟨nearCap_good_degree G q.c w q.B (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 (q.hBad h0),
    nearCap_good_link G q.c w q.B (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2 (q.hBad h0)⟩

theorem Single37Choice.bad_degree {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (q : Single37Choice G r j) (h0 : j≠0) {w : V} (hw : w∈q.B) :
    (cutNbrs G q.c).card-1 ≤ (cutNbrs G w).card := by
  have hB2 : q.B.card=2 := q.hBadTwo.resolve_left (fun h => (card_pos.mpr ⟨w,hw⟩).ne' h)
  exact nearCap_bad_degree G q.c w q.B (q.hBadSub hw) hw q.hBadSub hB2 (q.hBad h0)

theorem Single37Choice.nonweak_neighbors_high {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (q : Single37Choice G r j) (h0 : j≠0) (hW : nearPickWeak j=false) :
    cutNbrs G q.c⊆highVertices G := by
  intro w hw
  apply mem_highVertices.mpr
  by_cases hb : w∈q.B
  · have hD := q.bad_degree h0 hb
    have hJ : j≠1 := fun he => by
      subst j
      have h := q.hBadSize
      have hC : nearPickLossCount (1:Fin 9)=0 := by decide
      rw [hC] at h
      have h' := card_pos.mpr ⟨w,hb⟩
      omega
    have hV : j.val≠2 := of_decide_eq_false hW
    have hJ0 : j.val≠0 := fun h => h0 (Fin.ext h)
    have hJ1 : j.val≠1 := fun h => hJ (Fin.ext h)
    rw [q.hDegree h0, nearPickD,if_neg h0,if_neg hJ] at hD
    omega
  · have hD := (q.good_bounds h0 (mem_sdiff.mpr ⟨hw,hb⟩)).1
    have hz : j.val≠0 := fun h => h0 (Fin.ext h)
    rw [q.hDegree h0, nearPickD,if_neg h0] at hD
    split at hD <;> omega

#print axioms exists_single37_choice
end Wowii384b.Kernel
