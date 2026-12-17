import Single37Geometry
import Single37Local
import Single37Weights

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Single37Setup (G : SimpleGraph V) (r : Near37Profile G) (j : Fin 9) where
  q : Single37Choice G r j
  z : V
  x : V
  ell : V
  hz : z∉highVertices G
  hx : x∉highVertices G
  hEll : ell∈highVertices G
  hx2 : (cutNbrs G x).card=2
  hzNbr : cutNbrs G z={ell}

noncomputable def Single37Setup.C {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else {a.q.c}

noncomputable def Single37Setup.P {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := highVertices G\a.C

noncomputable def Single37Setup.L {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := if nearPickWeak j then ∅ else {a.x}

noncomputable def Single37Setup.J {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else cutNbrs G a.q.c\a.q.B

noncomputable def Single37Setup.B {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else a.q.B∩a.P

noncomputable def Single37Setup.E {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) : Finset V := if nearPickWeak j then ∅ else {a.ell}

noncomputable def Single37Setup.status {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) (w : V) : Fin 3 := if w∈a.J then 1 else if w∈a.B then 2 else 0

noncomputable def Single37Setup.available {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) (w : V) : Finset V :=
  if j≠0 ∧ w∈a.q.B then (cutNbrs G w).erase a.q.c else cutNbrs G w

noncomputable def Single37Setup.idx {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (_ : Single37Setup G r j) (w : V) : Fin 35 := by
  classical
  exact if hw : w∈highVertices G then r.e.symm ⟨w,hw⟩ else 0

noncomputable def Single37Setup.dNom {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) (w : V) : ℕ :=
  nearFullDegree r.upper r.near (a.idx w).val

noncomputable def Single37Setup.score {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9}
    (a : Single37Setup G r j) (w : V) : ℕ :=
  if w∈a.P then single37Role j (a.dNom w) (a.status w) (decide (w∈a.E))
  else if w∈a.C then alwaysCenterNumerator (nearPickP j) (nearPickD j) 21
  else (nearPickP j-2).choose 21

namespace Single37Setup
variable {G : SimpleGraph V} {r : Near37Profile G} {j : Fin 9} (a : Single37Setup G r j)
open Finset

theorem C_sub : a.C ⊆ highVertices G := by
  by_cases h0 : j=0
  · simp [C,h0]
  · simpa [C,h0] using a.q.hHigh

theorem P_card (hh : (highVertices G).card=35) : a.P.card=nearPickP j := by
  rw [P,card_sdiff_of_subset a.C_sub,hh]
  by_cases h0 : j=0 <;> simp [C,nearPickP,h0]

theorem PC : Disjoint a.P a.C := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

theorem B_sub : a.B⊆a.P := by
  by_cases h0 : j=0 <;> simp only [B,h0,if_true,if_false]
  · exact empty_subset _
  · exact inter_subset_right

theorem J_disjoint_B : Disjoint a.J a.B := by
  by_cases h0 : j=0
  · simp [J,h0]
  · simp only [J,B,h0,if_false]
    exact Finset.disjoint_left.mpr (fun _ h hn => (mem_sdiff.mp h).2 (mem_inter.mp hn).1)

theorem J_sub : a.J⊆a.P := by
  by_cases h0 : j=0
  · simp [J,h0]
  · intro w hw
    rw [J,if_neg h0] at hw
    have hc : G.Adj a.q.c w := mem_cutNbrs.mp (mem_sdiff.mp hw).1
    have hD := (a.q.good_bounds h0 hw).1
    have hz : j.val≠0 := fun h => h0 (Fin.ext h)
    rw [a.q.hDegree h0,nearPickD,if_neg h0] at hD
    have hd : 3 ≤ (cutNbrs G w).card := by split at hD <;> omega
    refine mem_sdiff.mpr ⟨mem_highVertices.mpr hd,?_⟩
    intro h
    have he : w=a.q.c := by simpa [C,h0] using h
    exact G.irrefl (he ▸ hc)

theorem J_lower : nearPickGainCount j≤a.J.card := by
  by_cases h0 : j=0
  · subst j; simp [J,nearPickGainCount,nearPickD]
  · rw [J,if_neg h0,card_sdiff_of_subset a.q.hBadSub,a.q.hDegree h0,nearPickGainCount]
    exact Nat.sub_le_sub_left a.q.hBadSize _

theorem B_upper : a.B.card≤nearPickLossCount j := by
  by_cases h0 : j=0
  · simp [B,h0]
  · rw [B,if_neg h0]
    exact (card_le_card inter_subset_left).trans a.q.hBadSize

theorem E_sub : a.E⊆a.P := by
  cases hW : nearPickWeak j
  · simp only [E,hW,Bool.false_eq_true,if_false]
    apply singleton_subset_iff.mpr
    refine mem_sdiff.mpr ⟨a.hEll,?_⟩
    by_cases h0 : j=0
    · simp [C,h0]
    · intro hc
      have he : a.ell=a.q.c := by simpa [C,h0] using hc
      have hNbr : a.ell∈cutNbrs G a.z := a.hzNbr.symm ▸ mem_singleton_self _
      have hn := mem_cutNbrs.mpr (mem_cutNbrs.mp hNbr).symm
      exact a.hz (a.q.nonweak_neighbors_high h0 hW (he ▸ hn))
  · simp [E,hW]

theorem PCL : Disjoint (a.P∪a.C) a.L := by
  cases hW : nearPickWeak j
  · simp only [L,hW,Bool.false_eq_true,if_false]
    apply Finset.disjoint_left.mpr
    intro w hw hl
    have he : w=a.x := mem_singleton.mp hl
    subst w
    exact a.hx ((mem_union.mp hw).elim (fun h => (mem_sdiff.mp h).1) (fun h => a.C_sub h))
  · simp [L,hW]

theorem status1 (w : V) : a.status w=1 ↔ w∈a.J := by
  by_cases hJ : w∈a.J
  · simp [status,hJ]
  · by_cases hB : w∈a.B <;> simp [status,hJ,hB]

theorem status2 (w : V) : a.status w=2 ↔ w∈a.B := by
  by_cases hJ : w∈a.J
  · have hb : w∉a.B := fun h => (Finset.disjoint_left.mp a.J_disjoint_B) hJ h
    simp [status,hJ,hb]
  · by_cases hB : w∈a.B <;> simp [status,hJ,hB]

theorem available_sub (w : V) : a.available w ⊆ cutNbrs G w := by
  unfold available
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem available_link (w c : V) (hc : c∈a.C) (hw : c∈a.available w) :
    cutNbrs G c⊆insert w (cutNbrs G w) := by
  have h0 : j≠0 := by intro h; simp [C,h] at hc
  have he : c=a.q.c := by simpa [C,h0] using hc
  subst c
  have hn := mem_cutNbrs.mpr (mem_cutNbrs.mp (a.available_sub _ hw)).symm
  have hNot : w∉a.q.B := by
    intro hb
    rw [available,if_pos ⟨h0,hb⟩] at hw
    exact (mem_erase.mp hw).1 rfl
  exact (a.q.good_bounds h0 (mem_sdiff.mpr ⟨hn,hNot⟩)).2

end Single37Setup
end Wowii384b.Kernel
