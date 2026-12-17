import Single36Geometry
import Near36Weights
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Single36Setup (G : SimpleGraph V) {extra : Bool} (r : Near36Profile G extra) (j : Fin 9) where
  q : Single36Choice G r j
  z : V
  A1 : Finset V
  A2 : Finset V
  ell : V
  hz : z∉highVertices G
  h12 : Disjoint A1 A2
  hHL : Disjoint (highVertices G) (A1∪A2)
  hInd : ∀ a∈A1∪A2, ∀ b∈A1∪A2, a∉cutNbrs G b
  hLow : ∀ v∈A1∪A2, 2≤(cutNbrs G v).card
  h1 : ∀ v∈A1, ((highVertices G)∩cutNbrs G v).card≤2
  h2 : ∀ v∈A2, ((highVertices G)∩cutNbrs G v).card≤1
  hCover : 35-near36H extra≤A1.card+2*A2.card
  hEll : ell∈highVertices G
  hzNbr : cutNbrs G z={ell}

noncomputable def Single36Setup.C {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else {a.q.c}

noncomputable def Single36Setup.P {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := highVertices G\a.C

noncomputable def Single36Setup.L1 {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := if nearPickWeak j then ∅ else a.A1

noncomputable def Single36Setup.L2 {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := if nearPickWeak j then ∅ else a.A2

noncomputable def Single36Setup.L {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := a.L1∪a.L2

noncomputable def Single36Setup.J {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else cutNbrs G a.q.c\capBadVertices G a.q.c

noncomputable def Single36Setup.B {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := by
  classical
  exact if j=0 then ∅ else capBadVertices G a.q.c∩a.P

noncomputable def Single36Setup.E {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) : Finset V := if nearPickWeak j then ∅ else {a.ell}

noncomputable def Single36Setup.status {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) (w : V) : Fin 3 := if w∈a.J then 1 else if w∈a.B then 2 else 0

noncomputable def Single36Setup.available {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) (w : V) : Finset V :=
  if j≠0 ∧ w∈capBadVertices G a.q.c then (cutNbrs G w).erase a.q.c else cutNbrs G w

noncomputable def Single36Setup.idx {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (_ : Single36Setup G r j) (w : V) : Fin (near36H extra) := by
  classical
  exact if hw : w∈highVertices G then r.e.symm ⟨w,hw⟩ else ⟨0,by cases extra <;> decide⟩

noncomputable def Single36Setup.dNom {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) (w : V) : ℕ :=
  near36DNom r.upper r.near (a.idx w).val

noncomputable def Single36Setup.score {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9}
    (a : Single36Setup G r j) (k : ℕ) (w : V) : ℕ :=
  if w∈a.P then near36Role (near36P extra j) k j (a.dNom w) (a.status w) (decide (w∈a.E))
  else if w∈a.C then alwaysCenterNumerator (near36P extra j) (nearPickD j) k
  else (near36P extra j-(if w∈a.L1 then 2 else 1)).choose k

namespace Single36Setup
variable {G : SimpleGraph V} {extra : Bool} {r : Near36Profile G extra} {j : Fin 9} (a : Single36Setup G r j)
open Finset

theorem C_sub : a.C ⊆ highVertices G := by
  by_cases h0 : j=0
  · simp [C,h0]
  · simpa [C,h0] using a.q.high

theorem P_card (hh : (highVertices G).card=near36H extra) : a.P.card=near36P extra j := by
  rw [P,card_sdiff_of_subset a.C_sub,hh]
  by_cases h0 : j=0 <;> simp [C,near36P,h0]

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

theorem L1sub : a.L1⊆a.A1 := by cases h : nearPickWeak j <;> simp [L1,h]

theorem L2sub : a.L2⊆a.A2 := by cases h : nearPickWeak j <;> simp [L2,h]

theorem Lsub : a.L⊆a.A1∪a.A2 := union_subset_union a.L1sub a.L2sub

theorem LDisjoint : Disjoint a.L1 a.L2 := a.h12.mono a.L1sub a.L2sub

theorem LInd : ∀ w∈a.L, ∀ x∈a.L, w∉cutNbrs G x :=
  fun w hw x hx => a.hInd w (a.Lsub hw) x (a.Lsub hx)

theorem LH : ∀ w∈a.L, w∉highVertices G := fun _ hw h =>
  (Finset.disjoint_left.mp a.hHL) h (a.Lsub hw)

theorem PCL : Disjoint (a.P∪a.C) a.L := Finset.disjoint_left.mpr (by
  intro w hw hl
  exact a.LH _ hl ((mem_union.mp hw).elim (fun h => (mem_sdiff.mp h).1) (fun h => a.C_sub h)))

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

end Single36Setup
end Wowii384b.Kernel
