import ActualRankUpgrade34

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem near_rank30_h32_forced_degree10 (G : SimpleGraph V)
    (e : Fin 32 ≃ (highVertices G:Set V)) (i : Fin 32) (hi : i.val=30)
    (hr : 32≤triangleCount G (e i).val)
    (hOrder : ∀ a b : Fin 32, a<b → b.val<31 → triangleCount G (e a).val<triangleCount G (e b).val) :
    10≤(cutNbrs G (e i).val).card := by
  classical
  let c := (e i).val
  let B := capBadVertices G c
  have hd9 : 9≤(cutNbrs G c).card := rank_degree_lower 32 _
    (by decide) (mem_highVertices.mp (e i).prop) (hr.trans (triangleCount_le_choose_cutNbrs G c))
  change 10≤(cutNbrs G c).card
  by_contra h
  have hd : (cutNbrs G c).card=9 := by omega
  let j : Fin 32 := 31
  have hSat := near_rank30_degree9_saturated G e i j hi rfl hr hd hOrder
  rcases hSat with ⟨_,h8,hG,_,hBlock⟩
  let f (w : V) : Fin 32 := if hw : w∈highVertices G then e.symm ⟨w,hw⟩ else 0
  have hBH : B⊆highVertices G := (capBadVertices_subset G c).trans
    (ranked_actual_cap_high G c (by
      simp only [hd]
      have h := (capMissingPairs_card G c)
      rw [hd] at h
      change 32≤triangleCount G c at hr
      change (capMissingPairs G c).card=36-triangleCount G c at h
      omega))
  have hf (w : V) (hw : w∈B) : (e (f w)).val=w := by
    simp only [f,dif_pos (hBH hw),Equiv.apply_symm_apply]
  let e' (a : Fin 31) : V := (e ⟨a.val,a.isLt.trans (by decide)⟩).val
  have hE' : StrictMono (fun a => triangleCount G (e' a)) := by
    intro a b hab
    exact hOrder ⟨a.val,a.isLt.trans (by decide)⟩ ⟨b.val,b.isLt.trans (by decide)⟩
      (Fin.lt_def.mpr (Fin.lt_def.mp hab)) b.isLt
  have hStep (w : V) (hw : w∈B) : f w∈Icc (23:Fin 32) 29 := by
    have hni : f w≠i := by
      intro he
      have h := hf w hw
      rw [he] at h
      exact G.irrefl (mem_cutNbrs.mp (h.symm ▸ capBadVertices_subset G c hw))
    have hnj : f w≠j := by
      intro he
      have h := hf w hw
      rw [he] at h
      exact (mem_sdiff.mp hG).2 (h.symm ▸ hw)
    have hi' : (f w).val≠30 := fun h=>hni (Fin.ext (h.trans hi.symm))
    have hj' : (f w).val≠31 := fun h=>hnj (Fin.ext h)
    have hlt : (f w).val<30 := by have := (f w).isLt; omega
    let u : Fin 31 := 30
    let v : Fin 31 := ⟨(f w).val,hlt.trans (by decide)⟩
    have hu : e' u=c := congrArg (fun a=> (e a).val) (Fin.ext hi.symm)
    have hv : e' v=w := hf w hw
    have hN : e' v∈cutNbrs G (e' u) := by rw [hu,hv]; exact capBadVertices_subset G c hw
    have hh := capBlockers_bad_rank_lower G e' hE' u v hN
    dsimp only at hh
    rw [hu,hv,hd,hBlock w hw] at hh
    change 23≤(f w).val at hh
    exact mem_Icc.mpr ⟨Fin.le_def.mpr hh,Fin.le_def.mpr (by change (f w).val≤29; omega)⟩
  have hC := card_le_card_of_injOn f (s:=B) (t:=Icc (23:Fin 32) 29) hStep (by
    intro a ha b hb he
    rw [←hf a ha,←hf b hb,he])
  change B.card=8 at h8
  have h7 : (Icc (23:Fin 32) 29).card=7 := by decide +kernel
  omega

#print axioms near_rank30_h32_forced_degree10
end Wowii384b.Kernel

