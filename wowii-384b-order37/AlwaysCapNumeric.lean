
import AlwaysCapKernel

namespace Wowii384b.Marking
open Finset

def alwaysMask (t : ℕ) (m : Caps39) : Caps39 :=
  fun j => if caps39Rank j < t-2 then m j else true

def alwaysIndices (t : ℕ) (m : Caps39) : Finset (Fin 6) :=
  caps39Alive (alwaysMask t m)

def alwaysSlots (t : ℕ) (m : Caps39) : Finset ℕ :=
  (alwaysIndices t m).image caps39Rank

def alwaysDegree (t : ℕ) (m : Caps39) (i : ℕ) : ℕ :=
  if i < t-2 then caps39Degree m i else 3

def alwaysK (p : ℕ) : ℕ := (5*p+4)/8

def alwaysP (t h : ℕ) (m : Caps39) : ℕ :=
  h-(alwaysIndices t m).card

def alwaysSponsorCount (t h : ℕ) (m : Caps39) : ℕ :=
  if t = 39 ∧ h = 37 ∧ (alwaysIndices t m).card = 0 then 1
  else caps39High (alwaysMask t m)

def alwaysGain (p k : ℕ) : ℕ :=
  min (capMinGain p k) (fastCapOne p 10 k-fastNominal p 10 k)

theorem alwaysGain_le (p k d : ℕ) (hd : 3 ≤ d) (hD : d ≤ 10) :
    alwaysGain p k ≤ oneFixedNumerator p d k - nominalNumerator p d k := by
  by_cases h : d ≤ 9
  · exact (min_le_left _ _).trans (capMinGain_le p k d hd h)
  · have he : d=10 := by omega
    subst d
    unfold alwaysGain
    rw [fastCapOne_eq,fastNominal_eq]
    exact min_le_right _ _

def fastAlwaysCenter (p d k : ℕ) : ℕ :=
  fastChoose p k-fastGuarded (p-d) k d-d*fastGuarded (p-d) k (d-1)

theorem fastAlwaysCenter_eq (p d k : ℕ) :
    fastAlwaysCenter p d k = alwaysCenterNumerator p d k := by
  simp [fastAlwaysCenter,alwaysCenterNumerator,fastChoose_eq,fastGuarded_eq]

def fastAlwaysHigh (t h : ℕ) (m : Caps39) : ℕ :=
  let p := alwaysP t h m
  let k := alwaysK p
  ((List.range h).map (fun i =>
    if i ∈ alwaysSlots t m then 0 else fastNominal p (alwaysDegree t m i) k)).sum +
    ∑ j ∈ alwaysIndices t m, fastAlwaysCenter p (j.val+3) k

def alwaysHigh (t h : ℕ) (m : Caps39) : ℕ :=
  let p := alwaysP t h m
  let k := alwaysK p
  (∑ i : Fin h, if i.val ∈ alwaysSlots t m then 0
    else nominalNumerator p (alwaysDegree t m i.val) k) +
    ∑ j ∈ alwaysIndices t m, alwaysCenterNumerator p (j.val+3) k

theorem fastAlwaysHigh_eq (t h : ℕ) (m : Caps39) : fastAlwaysHigh t h m = alwaysHigh t h m := by
  unfold fastAlwaysHigh alwaysHigh
  dsimp only
  simp only [fastNominal_eq,fastAlwaysCenter_eq]
  apply congrArg (fun z : ℕ => z + ∑ j ∈ alwaysIndices t m,
    alwaysCenterNumerator (alwaysP t h m) (j.val+3) (alwaysK (alwaysP t h m)))
  let f := fun i => if i ∈ alwaysSlots t m then 0 else
    nominalNumerator (alwaysP t h m) (alwaysDegree t m i) (alwaysK (alwaysP t h m))
  rw [← Finset.sum_range f]
  change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
  have hh (a : ℕ) : ((List.range a).map f).sum = ∑ i ∈ Finset.range a, f i := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  exact hh h

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem always39FastScore :
    ∀ (t : Fin 40) (extra : Bool) (m : Caps39), 21 ≤ t.val → t.val % 2 = 1 →
      let h := baselineH t.val extra
      let p := alwaysP t.val h m
      let k := alwaysK p
      fastChoose p k*((t.val+1)/2-1) <
        fastAlwaysHigh t.val h m + (38-h)*fastChoose (p-2) k +
          alwaysSponsorCount t.val h m * alwaysGain p k := by decide +kernel

theorem always39Score (t h : ℕ) (m : Caps39)
    (ht21 : 21 ≤ t) (ht40 : t < 40) (hOdd : t%2=1) (hh : h=t-2 ∨ h=t-1) :
    let p := alwaysP t h m
    let k := alwaysK p
    p.choose k*((t+1)/2-1) <
      alwaysHigh t h m + (38-h)*(p-2).choose k +
        alwaysSponsorCount t h m * alwaysGain p k := by
  have haux (b : Bool) (he : baselineH t b = h) :
      let p := alwaysP t h m
      let k := alwaysK p
      p.choose k*((t+1)/2-1) <
        alwaysHigh t h m + (38-h)*(p-2).choose k +
          alwaysSponsorCount t h m * alwaysGain p k := by
    have q := always39FastScore ⟨t,ht40⟩ b m ht21 hOdd
    dsimp only at q
    simpa only [he,fastChoose_eq,fastAlwaysHigh_eq] using q
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

theorem alwaysDegree_bounds (t i : ℕ) (m : Caps39) (ht40 : t < 40) :
    3 ≤ alwaysDegree t m i ∧ alwaysDegree t m i ≤ 10 := by
  unfold alwaysDegree
  split
  · rename_i hi
    have h := caps39_degree_numeric_bounds m ⟨i,by omega⟩
    exact ⟨h.1,h.2.1⟩
  · decide

theorem alwaysPool_large (t h : ℕ) (m : Caps39) (ht21 : 21 ≤ t) (hh : t-2 ≤ h) :
    13 ≤ alwaysP t h m := by
  have hg := card_le_univ (alwaysIndices t m)
  rw [Fintype.card_fin] at hg
  unfold alwaysP
  omega

theorem alwaysK_half (p : ℕ) : p-1 ≤ 2*alwaysK p := by
  unfold alwaysK
  omega

#print axioms always39FastScore
end Wowii384b.Marking
