/- SPDX-License-Identifier: MIT -/
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin

namespace AdjPairGrouping
open Finset

def score {k : ℕ} (color : Fin k → Bool → Bool) (i : Fin k) : ℕ :=
    (if color i false then 1 else 0) + (if color i true then 1 else 0)

theorem score_le {k : ℕ} (color : Fin k → Bool → Bool) (i : Fin k) : score color i ≤ 2 := by
  unfold score
  split <;> split <;> omega

def bucket {k : ℕ} (color : Fin k → Bool → Bool) (r : ℕ) : Finset (Fin k) :=
  univ.filter (fun i => score color i = r)

theorem mem_bucket {k : ℕ} {color : Fin k → Bool → Bool} {i : Fin k} {r : ℕ} :
    i ∈ bucket color r ↔ score color i = r := by simp [bucket]

theorem bucket_counts {k : ℕ} (color : Fin k → Bool → Bool)
    (hbal : ∑ i, score color i = k) :
    (bucket color 0).card = (bucket color 2).card ∧
    (bucket color 0).card + (bucket color 1).card + (bucket color 2).card = k := by
  have hcount : ∑ i : Fin k,
      ((if score color i=0 then 1 else 0)+(if score color i=1 then 1 else 0)+(if score color i=2 then 1 else 0) : ℕ) = k := by
    calc
      _ = ∑ _i : Fin k, (1:ℕ) := by
        apply sum_congr rfl
        intro i _
        have hi := score_le color i
        split <;> split <;> split <;> omega
      _ = k := by simp
  simp only [sum_add_distrib, sum_boole] at hcount
  change (bucket color 0).card + (bucket color 1).card + (bucket color 2).card = k at hcount
  have hsum : ∑ i : Fin k, score color i =
      ∑ i : Fin k, ((if score color i=1 then 1 else 0)+2*(if score color i=2 then 1 else 0) : ℕ) := by
    apply sum_congr rfl
    intro i _
    have hi := score_le color i
    split <;> split <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_boole] at hsum
  change (∑ i : Fin k, score color i) = (bucket color 1).card+2*(bucket color 2).card at hsum
  rw [hbal] at hsum
  exact ⟨by omega,hcount⟩

def halfSwap (r : ℕ) (x : Fin (2*r)) : Fin (2*r) :=
    ⟨if x.val<r then x.val+r else x.val-r, by split <;> omega⟩

theorem halfSwap_involutive (r : ℕ) : Function.Involutive (halfSwap r) := by
  intro x
  apply Fin.ext
  unfold halfSwap
  dsimp
  split <;> split <;> omega

theorem halfSwap_ne (r : ℕ) (x : Fin (2*r)) : halfSwap r x ≠ x := by
  intro he
  have hv := congrArg Fin.val he
  unfold halfSwap at hv
  dsimp at hv
  split at hv <;> omega

/-- Any balanced two-coloring of k adjacent pairs, with k even, can pair
the pairs without fixed points so that every resulting quartet has two
lengths of each color. -/
theorem pairing {k : ℕ} (hk : Even k) (color : Fin k → Bool → Bool)
    (hbal : ∑ i, score color i = k) :
    ∃ p : Fin k → Fin k, Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      ∀ i, score color i + score color (p i) = 2 := by
  classical
  have hc := bucket_counts color hbal
  let A := bucket color 0
  let B := bucket color 2
  let M := bucket color 1
  have hAB : A.card=B.card := hc.1
  have hm : ∃ r, M.card=2*r := by
    obtain ⟨s,hs⟩ := hk
    exact ⟨s-A.card,by dsimp [A,B,M] at *; omega⟩
  obtain ⟨r,hr⟩ := hm
  let e : A ≃ B := Finset.equivOfCardEq hAB
  let f : M ≃ Fin (2*r) := M.equivFinOfCardEq hr
  let p : Fin k → Fin k := fun i =>
    if h0 : score color i=0 then (e ⟨i,mem_bucket.mpr h0⟩).val
    else if h2 : score color i=2 then (e.symm ⟨i,mem_bucket.mpr h2⟩).val
    else (f.symm (halfSwap r (f ⟨i,mem_bucket.mpr (by have := score_le color i;omega)⟩))).val
  have p0 (i : Fin k) (hi : score color i=0) :
      p i = (e ⟨i,mem_bucket.mpr hi⟩).val := by simp [p,hi]
  have p2 (i : Fin k) (hi : score color i=2) :
      p i = (e.symm ⟨i,mem_bucket.mpr hi⟩).val := by simp [p,hi]
  have p1 (i : Fin k) (hi : score color i=1) :
      p i = (f.symm (halfSwap r (f ⟨i,mem_bucket.mpr hi⟩))).val := by simp [p,hi]
  have h0 (i : Fin k) (hi : score color i=0) : score color (p i)=2 := by
    rw [p0 i hi]
    exact mem_bucket.mp (e ⟨i,mem_bucket.mpr hi⟩).property
  have h2 (i : Fin k) (hi : score color i=2) : score color (p i)=0 := by
    rw [p2 i hi]
    exact mem_bucket.mp (e.symm ⟨i,mem_bucket.mpr hi⟩).property
  have h1 (i : Fin k) (hi : score color i=1) : score color (p i)=1 := by
    rw [p1 i hi]
    exact mem_bucket.mp (f.symm (halfSwap r (f ⟨i,mem_bucket.mpr hi⟩))).property
  refine ⟨p,?_,?_,?_⟩
  · intro i
    by_cases hi : score color i=0
    · rw [p2 (p i) (h0 i hi)]
      have he : (⟨p i,mem_bucket.mpr (h0 i hi)⟩ : B) = e ⟨i,mem_bucket.mpr hi⟩ := Subtype.ext (p0 i hi)
      rw [he,e.symm_apply_apply]
    · by_cases hj : score color i=2
      · rw [p0 (p i) (h2 i hj)]
        have he : (⟨p i,mem_bucket.mpr (h2 i hj)⟩ : A) = e.symm ⟨i,mem_bucket.mpr hj⟩ := Subtype.ext (p2 i hj)
        rw [he,e.apply_symm_apply]
      · have hk1 : score color i=1 := by have := score_le color i; omega
        rw [p1 (p i) (h1 i hk1)]
        have he : (⟨p i,mem_bucket.mpr (h1 i hk1)⟩ : M) =
          f.symm (halfSwap r (f ⟨i,mem_bucket.mpr hk1⟩)) := Subtype.ext (p1 i hk1)
        rw [he,f.apply_symm_apply,halfSwap_involutive r,f.symm_apply_apply]
  · intro i he
    by_cases hi : score color i=0
    · have hc0:=h0 i hi
      rw [he,hi] at hc0
      omega
    · by_cases hj : score color i=2
      · have hc2:=h2 i hj
        rw [he,hj] at hc2
        omega
      · have hk1 : score color i=1 := by have := score_le color i; omega
        have hEq : (f.symm (halfSwap r (f ⟨i,mem_bucket.mpr hk1⟩))) = (⟨i,mem_bucket.mpr hk1⟩ : M) :=
          Subtype.ext ((p1 i hk1).symm.trans he)
        apply halfSwap_ne r (f ⟨i,mem_bucket.mpr hk1⟩)
        have hEq' := congrArg f hEq
        simpa using hEq'
  · intro i
    by_cases hi : score color i=0
    · rw [hi,h0 i hi]
    · by_cases hj : score color i=2
      · rw [hj,h2 i hj]
      · have hk1 : score color i=1 := by have := score_le color i; omega
        rw [hk1,h1 i hk1]

#print axioms score_le
#print axioms bucket_counts
#print axioms halfSwap_involutive
#print axioms halfSwap_ne
#print axioms pairing
end AdjPairGrouping
