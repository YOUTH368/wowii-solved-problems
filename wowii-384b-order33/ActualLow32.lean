import Single36Geometry
import H32NumericLemmas

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Low32Shape (G : SimpleGraph V) where
  z : V
  x : V
  l : V
  zLow : z∉highVertices G
  xLow : x∉highVertices G
  zx : z≠x
  low : (highVertices G)ᶜ={z,x}
  lHigh : l∈highVertices G
  zNbrs : cutNbrs G z={l}
  xDeg : (cutNbrs G x).card=2
  xNbrs : cutNbrs G x⊆highVertices G

theorem exists_low32_shape (G : SimpleGraph V) (hshape : CanonicalShape G)
    (hn : Fintype.card V=(highVertices G).card+2)
    (hz0 : 0∈countSet G) : Nonempty (Low32Shape G) := by
  classical
  rcases hshape with ⟨_,hPos⟩ | ⟨z,l,hz,hl,hzl,_,hUnique,hZ⟩
  · obtain ⟨w,_,hw⟩ := mem_image.mp hz0
    have := hPos w
    omega
  let H := highVertices G
  let N := cutNbrs G
  obtain ⟨hzH,hlH⟩ := canonical_leaf_support G hz hl hzl hZ
  have hzN : N z={l} := by ext v; rw [mem_cutNbrs,mem_singleton,hZ]
  have hzC : z∈Hᶜ := mem_compl.mpr hzH
  have hComp : Hᶜ.card=2 := by rw [card_compl,hn]; change H.card+2-H.card=2; omega
  have hErase : (Hᶜ.erase z).card=1 := by rw [card_erase_of_mem hzC,hComp]
  obtain ⟨x,hE⟩ := card_eq_one.mp hErase
  have hx := mem_erase.mp (hE.symm ▸ mem_singleton_self x)
  have hxH := mem_compl.mp hx.2
  have hFull : Hᶜ={z,x} := by rw [←insert_erase hzC,hE]
  have hxT : 0<triangleCount G x := Nat.pos_of_ne_zero fun h=>hx.1 (hUnique x h)
  have hxD : (N x).card=2 := by
    have h := pos_triangle_degree_ge_two G x hxT
    change 2≤(N x).card at h
    have h' : ¬3≤(N x).card := fun h => hxH (mem_highVertices.mpr h)
    omega
  have hxN : N x⊆H := by
    intro v hv
    by_contra hV
    have hC : v∈Hᶜ := mem_compl.mpr hV
    rw [hFull,mem_insert,mem_singleton] at hC
    rcases hC with rfl | rfl
    · have h : x∈N v := mem_cutNbrs.mpr (mem_cutNbrs.mp hv).symm
      rw [hzN] at h
      exact hxH ((mem_singleton.mp h).symm ▸ hlH)
    · exact G.irrefl (mem_cutNbrs.mp hv)
  exact ⟨⟨z,x,l,hzH,hxH,Ne.symm hx.1,hFull,hlH,hzN,hxD,hxN⟩⟩

namespace Low32Shape
variable {G : SimpleGraph V} (F : Low32Shape G)

noncomputable def L : Finset V := {F.x}

noncomputable def lowSingleCount (w : V) : Fin 3 :=
  ⟨if w∈cutNbrs G F.x then 1 else 0,by split <;> decide⟩

noncomputable def leafSupport (w : V) : Bool := decide (w∈cutNbrs G F.z)

theorem L_low (w : V) (hw : w∈F.L) : w∉highVertices G := (mem_singleton.mp hw).symm ▸ F.xLow

theorem L_ind (a : V) (ha : a∈F.L) (b : V) (hb : b∈F.L) : a∉cutNbrs G b := by
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  exact fun h=>G.irrefl (mem_cutNbrs.mp h)

theorem low_outside (w : V) : w∉highVertices G ↔ w=F.z ∨ w=F.x := by
  rw [←mem_compl,F.low,mem_insert,mem_singleton]

theorem lowSingle_le (w : V) : (F.lowSingleCount w).val≤1 := by
  unfold lowSingleCount
  dsimp only
  split <;> decide

theorem positive_neighbors_count (w : V) :
    (({F.x}:Finset V)∩cutNbrs G w).card=(F.lowSingleCount w).val := by
  classical
  have h1 : F.x∈cutNbrs G w ↔ w∈cutNbrs G F.x :=
    ⟨fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm,fun h=>mem_cutNbrs.mpr (mem_cutNbrs.mp h).symm⟩
  by_cases h : F.x∈cutNbrs G w <;> simp [singleton_inter_of_mem,singleton_inter_of_notMem,lowSingleCount,←h1,h]

end Low32Shape

#print axioms exists_low32_shape
end Wowii384b.Kernel

