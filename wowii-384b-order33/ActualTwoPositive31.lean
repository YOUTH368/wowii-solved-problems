import ActualLowPair34
import Single36Geometry

namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Low31Shape (G : SimpleGraph V) where
  z : V
  x : V
  y : V
  l : V
  zLow : z∉highVertices G
  xLow : x∉highVertices G
  yLow : y∉highVertices G
  zx : z≠x
  zy : z≠y
  xy : x≠y
  low : (highVertices G)ᶜ={z,x,y}
  lHigh : l∈highVertices G
  zNbrs : cutNbrs G z={l}
  xDeg : (cutNbrs G x).card=2
  yDeg : (cutNbrs G y).card=2
  pair : Bool
  edges : if pair then ∃ c∈highVertices G, cutNbrs G x={y,c} ∧ cutNbrs G y={x,c}
    else cutNbrs G x⊆highVertices G ∧ cutNbrs G y⊆highVertices G

theorem exists_low31_shape (G : SimpleGraph V) (hc : G.Connected) (hshape : CanonicalShape G)
    (hn : Fintype.card V=(highVertices G).card+3) (h3 : 3<Fintype.card V)
    (hz0 : 0∈countSet G) : Nonempty (Low31Shape G) := by
  classical
  rcases hshape with ⟨_,hPos⟩ | ⟨z,l,hz,hl,hzl,hKernel,hUnique,hZ⟩
  · obtain ⟨w,_,hw⟩ := mem_image.mp hz0
    have := hPos w
    omega
  let H := highVertices G
  let N := cutNbrs G
  obtain ⟨hzH,hlH⟩ := canonical_leaf_support G hz hl hzl hZ
  have hzN : N z={l} := by ext v; rw [mem_cutNbrs,mem_singleton,hZ]
  have hzC : z∈Hᶜ := mem_compl.mpr hzH
  have hComp : Hᶜ.card=3 := by rw [card_compl,hn]; change H.card+3-H.card=3; omega
  have hErase : (Hᶜ.erase z).card=2 := by rw [card_erase_of_mem hzC,hComp]
  obtain ⟨x,y,hxy,hE⟩ := card_eq_two.mp hErase
  have hx := mem_erase.mp (hE.symm ▸ mem_insert_self x ({y}:Finset V))
  have hy := mem_erase.mp (hE.symm ▸ mem_insert_of_mem (mem_singleton_self y))
  have hxH := mem_compl.mp hx.2
  have hyH := mem_compl.mp hy.2
  have hFull : Hᶜ={z,x,y} := by rw [←insert_erase hzC,hE]
  have hxT : 0<triangleCount G x := Nat.pos_of_ne_zero fun h=>hx.1 (hUnique x h)
  have hyT : 0<triangleCount G y := Nat.pos_of_ne_zero fun h=>hy.1 (hUnique y h)
  have hxD : (N x).card=2 := by
    have h := pos_triangle_degree_ge_two G x hxT
    change 2≤(N x).card at h
    have h' : ¬3≤(N x).card := fun h => hxH (mem_highVertices.mpr h)
    omega
  have hyD : (N y).card=2 := by
    have h := pos_triangle_degree_ge_two G y hyT
    change 2≤(N y).card at h
    have h' : ¬3≤(N y).card := fun h => hyH (mem_highVertices.mpr h)
    omega
  by_cases hAdj : G.Adj x y
  · obtain ⟨c,hC,_⟩ := low_pair_exact_high_support G hc h3
      (Or.inr ⟨z,l,hz,hl,hzl,hKernel,hUnique,hZ⟩)
      x y (mem_lowTwo.mpr hxD) (mem_lowTwo.mpr hyD) hAdj
    exact ⟨⟨z,x,y,l,hzH,hxH,hyH,Ne.symm hx.1,Ne.symm hy.1,hxy,hFull,hlH,hzN,hxD,hyD,true,
      ⟨c,hC⟩⟩⟩
  · have hLow (w v : V) (hw : w=x ∨ w=y) (hv : v∈N w) (hV : v∉H) : False := by
      have hC : v∈Hᶜ := mem_compl.mpr hV
      rw [hFull,mem_insert,mem_insert,mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · have he : w=l := mem_singleton.mp (hzN ▸ mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm)
        exact hw.elim (fun h => hxH (h ▸ (he.symm ▸ hlH))) (fun h => hyH (h ▸ (he.symm ▸ hlH)))
      · rcases hw with rfl | rfl
        · exact G.irrefl (mem_cutNbrs.mp hv)
        · exact hAdj (mem_cutNbrs.mp hv).symm
      · rcases hw with rfl | rfl
        · exact hAdj (mem_cutNbrs.mp hv)
        · exact G.irrefl (mem_cutNbrs.mp hv)
    exact ⟨⟨z,x,y,l,hzH,hxH,hyH,Ne.symm hx.1,Ne.symm hy.1,hxy,hFull,hlH,hzN,hxD,hyD,false,
      ⟨fun v hv=>by by_contra h; exact hLow x v (Or.inl rfl) hv h,
       fun v hv=>by by_contra h; exact hLow y v (Or.inr rfl) hv h⟩⟩⟩

#print axioms exists_low31_shape
end Wowii384b.Kernel

