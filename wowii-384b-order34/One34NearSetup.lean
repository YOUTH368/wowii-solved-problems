import One34NearProfile
import CountOneDegree35

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure One34NearSetup (G : SimpleGraph V) (r : One34Data G) (j : Fin 9) where
  q : One34NearChoice G r j
  z : V
  m : NearMask
  hDegree : ∀ i : Fin 34, one34NearNom m i.val≤(cutNbrs G (r.e i).val).card
  hJ : j=0 ∨ 4≤j.val
  hz : z∉highVertices G
  hzNbr : z∈cutNbrs G (r.e 0).val
  hFirst : (cutNbrs G (r.e 0).val).card=3

noncomputable def One34NearSetup.C {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else {a.q.c}

noncomputable def One34NearSetup.P {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) : Finset V := highVertices G\a.C

noncomputable def One34NearSetup.J {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else cutNbrs G a.q.c\capBadVertices G a.q.c

noncomputable def One34NearSetup.B {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else capBadVertices G a.q.c∩a.P

noncomputable def One34NearSetup.E {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (_a : One34NearSetup G r j) : Finset V := {(r.e 0).val}

noncomputable def One34NearSetup.status {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) (w : V) : Fin 3 := if w∈a.J then 1 else if w∈a.B then 2 else 0

noncomputable def One34NearSetup.available {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) (w : V) : Finset V :=
  if j≠0 ∧ w∈capBadVertices G a.q.c then (cutNbrs G w).erase a.q.c else cutNbrs G w

noncomputable def One34NearSetup.idx {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (_ : One34NearSetup G r j) (w : V) : Fin 34 := by
  classical
  exact if hw : w∈highVertices G then r.e.symm ⟨w,hw⟩ else 0

noncomputable def One34NearSetup.dNom {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) (w : V) : ℕ :=
  one34NearNom a.m (a.idx w).val

noncomputable def One34NearSetup.score {G : SimpleGraph V} {r : One34Data G} {j : Fin 9}
    (a : One34NearSetup G r j) (k : ℕ) (w : V) : ℕ :=
  if w∈a.P then near36Role (near36P true j) k j (a.dNom w) (a.status w) (decide (w∈a.E))
  else if w∈a.C then alwaysCenterNumerator (near36P true j) (nearPickD j) k
  else 0

namespace One34NearSetup
variable {G : SimpleGraph V} {r : One34Data G} {j : Fin 9} (a : One34NearSetup G r j)
open Finset

theorem C_sub : a.C ⊆ highVertices G := by
  by_cases h0 : j=0
  · simp [C,h0]
  · simpa [C,h0] using a.q.high

theorem P_card (hh : (highVertices G).card=34) : a.P.card=near36P true j := by
  rw [P,card_sdiff_of_subset a.C_sub,hh]
  by_cases h0 : j=0 <;> simp [C,near36P,near36H,h0]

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
    have hD := capGoodNeighbor_degree G a.q.c w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    have hz : j.val≠0 := fun h => h0 (Fin.ext h)
    rw [a.q.degree h0,nearPickD,if_neg h0] at hD
    have hd : 3 ≤ (cutNbrs G w).card := by split at hD <;> omega
    refine mem_sdiff.mpr ⟨mem_highVertices.mpr hd,?_⟩
    intro h
    have he : w=a.q.c := by simpa [C,h0] using h
    exact G.irrefl (he ▸ hc)

theorem J_lower : near36GainCount j≤a.J.card := by
  by_cases h0 : j=0
  · subst j; simp [J,near36GainCount,nearPickD]
  · rw [J,if_neg h0,card_sdiff_of_subset (capBadVertices_subset G a.q.c),a.q.degree h0,near36GainCount]
    exact Nat.sub_le_sub_left ((capBadVertices_card_le G a.q.c).trans (Nat.mul_le_mul_left _ (a.q.defect h0))) _

theorem B_upper : a.B.card≤near36LossCount j := by
  by_cases h0 : j=0
  · simp [B,h0]
  · rw [B,if_neg h0]
    exact (card_le_card inter_subset_left).trans ((capBadVertices_card_le G a.q.c).trans (Nat.mul_le_mul_left _ (a.q.defect h0)))

theorem firstP : (r.e 0).val∈a.P := by
  refine mem_sdiff.mpr ⟨(r.e 0).prop,?_⟩
  by_cases h0 : j=0
  · simp [C,h0]
  · have hJ := a.hJ.resolve_left h0
    have hD : 5≤nearPickD j := by
      unfold nearPickD
      rw [if_neg h0,if_neg (fun h => by subst j; exact (by decide : ¬4≤(1 : Fin 9).val) hJ)]
      omega
    rw [C,if_neg h0]
    intro h
    have he := mem_singleton.mp h
    have hOld := a.hFirst
    rw [he,a.q.degree h0] at hOld
    omega

theorem E_sub : a.E⊆a.P := singleton_subset_iff.mpr a.firstP

theorem first_no_neighbor (h0 : j≠0) : (r.e 0).val∉cutNbrs G a.q.c := by
  intro h
  have hLow := capNeighbor_degree G a.q.c (r.e 0).val h
  rw [a.q.degree h0,a.hFirst] at hLow
  have hDef := a.q.defect h0
  have hall : ∀ j : Fin 9, 4≤j.val → 4≤nearPickD j-near36Defect j := by decide +kernel
  have hH := hall j (a.hJ.resolve_left h0)
  omega

theorem first_status : a.status (r.e 0).val=0 := by
  by_cases h0 : j=0
  · simp [status,J,B,h0]
  · have hJ : (r.e 0).val∉a.J := by
      rw [J,if_neg h0]
      exact fun h => a.first_no_neighbor h0 (mem_sdiff.mp h).1
    have hb : (r.e 0).val∉a.B := by
      rw [B,if_neg h0]
      exact fun h => a.first_no_neighbor h0 (capBadVertices_subset G a.q.c (mem_inter.mp h).1)
    simp [status,hJ,hb]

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
  have hNot : w∉capBadVertices G a.q.c := by
    intro hb
    rw [available,if_pos ⟨h0,hb⟩] at hw
    exact (mem_erase.mp hw).1 rfl
  exact capGoodNeighbors_link G a.q.c w hn hNot

end One34NearSetup
end Wowii384b.Kernel
