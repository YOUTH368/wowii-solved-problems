import MaxCutLeaf33

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem flip_cut_balanced_sum (G : SimpleGraph V) (c : V → Bool) (v : V) :
    let f := Function.update c v (!c v)
    cutScore G f+2*rowCost G c v=cutScore G c+2*rowCost G f v := by
  dsimp only
  rw [cutScore_split G (Function.update c v (!c v)) v, cutScore_split G c v, maxCut_flip_sub G c v]
  omega

theorem leaf_support_three_cross_of_failure (G : SimpleGraph V) (c : V → Bool)
    (hMax : ∀ f, cutScore G f≤cutScore G c) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1) (hF : Fails G)
    (q z : V) (hq : q∈highVertices G) (hz : cutNbrs G z={q}) :
    3≤(crossNbrs G c q).card := by
  classical
  have hqN : q∈cutNbrs G z := by simp [hz]
  have hzQ : z≠q := fun e=>G.irrefl (mem_cutNbrs.mp (e ▸ hqN))
  have hzLow : z∉highVertices G := by rw [mem_highVertices,hz,card_singleton]; decide
  have hStrict := maximal_cut_strict_high G c hMax m hH hT hF q hq
  have h3 := mem_highVertices.mp hq
  by_contra h
  have hC : (crossNbrs G c q).card=2 := by omega
  have hD : (cutNbrs G q).card=3 := by omega
  let f := Function.update c q (!c q)
  let g := Function.update f z (!f z)
  have hQr : rowCost G c q=2 := (rowCost_eq_card G c q).trans hC
  have hFr : rowCost G f q=1 := by
    have he := flip_row_sum G c q
    change rowCost G c q+rowCost G f q=_ at he
    omega
  have hzCross : c z≠c q := by
    have hl := maximal_cut_stable G c hMax z
    rw [hz,card_singleton] at hl
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<(crossNbrs G c z).card by omega)
    have hh := mem_crossNbrs.mp hx
    have he : x=q := by have := mem_cutNbrs.mpr hh.1; rwa [hz,mem_singleton] at this
    exact he ▸ hh.2
  have hfEq : f z=f q := by
    simp only [f,Function.update_self,Function.update_of_ne hzQ]
    exact Bool.eq_not_of_ne hzCross
  have hFz : rowCost G f z=0 := by
    rw [rowCost_eq_card,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := mem_crossNbrs.mp hx
    have hq' : x=q := by have := mem_cutNbrs.mpr hx'.1; rwa [hz,mem_singleton] at this
    exact hx'.2 (hq'.symm ▸ hfEq)
  have hGz : rowCost G g z=1 := by
    have he := flip_row_sum G f z
    change rowCost G f z+rowCost G g z=_ at he
    rw [hz,card_singleton] at he
    omega
  have h1 := flip_cut_balanced_sum G c q
  have h2 := flip_cut_balanced_sum G f z
  change cutScore G f+2*rowCost G c q=cutScore G c+2*rowCost G f q at h1
  change cutScore G g+2*rowCost G f z=cutScore G f+2*rowCost G g z at h2
  have hTie : cutScore G g=cutScore G c := by omega
  have hGmax (k : V→Bool) : cutScore G k≤cutScore G g := by rw [hTie]; exact hMax k
  have hCg := highSide_balanced_of_failure G g hGmax m hH hT hF (c q)
  have hCc := highSide_balanced_of_failure G c hMax m hH hT hF (c q)
  have hErase : highSide G g (c q)=(highSide G c (c q)).erase q := by
    ext v
    rw [highSide_mem,mem_erase,highSide_mem]
    by_cases hv : v∈highVertices G
    · have hvZ : v≠z := fun he=>hzLow (he ▸ hv)
      by_cases hvQ : v=q
      · subst v
        simp [g,f,hvZ]
      · simp [g,f,hvZ,hvQ,hv]
    · simp [hv]
  have hqmem : q∈highSide G c (c q) := highSide_mem.mpr ⟨hq,rfl⟩
  have hPos := card_pos.mpr ⟨q,hqmem⟩
  rw [hErase,card_erase_of_mem hqmem,hCc] at hCg
  omega

theorem no_failure_even_high_low_degs_support_leaves (G : SimpleGraph V) (m : ℕ)
    (hH : (highVertices G).card=2*m) (hT : (countSet G).card=2*m+1)
    (hSize : m/2+Fintype.card V-2*m+1<m)
    (hDeg : ∀ v∈highVertices G,(cutNbrs G v).card=3 → ∃ z : V,cutNbrs G z={v}) :
    ¬ Fails G := by
  apply no_failure_even_high_cross_three G m hH hT hSize
  intro c hMax hF v hv
  by_cases h3 : (cutNbrs G v).card=3
  · obtain ⟨z,hz⟩ := hDeg v hv h3
    exact leaf_support_three_cross_of_failure G c hMax m hH hT hF v z hv hz
  · have hNom := mem_highVertices.mp hv
    have hCut := maximal_cut_strict_high G c hMax m hH hT hF v hv
    omega

#print axioms no_failure_even_high_low_degs_support_leaves
end Wowii384b.Kernel

