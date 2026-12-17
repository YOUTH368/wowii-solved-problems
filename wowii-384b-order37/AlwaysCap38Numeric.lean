
import AlwaysCapClose

namespace Wowii384b.Marking
open Finset

def alwaysK38 (p : ℕ) : ℕ := if p = 36 then 22 else alwaysK p

theorem alwaysK38_half (p : ℕ) : p-1 ≤ 2*alwaysK38 p := by
  unfold alwaysK38
  split
  · omega
  · exact alwaysK_half p

def alwaysHighAt (t h : ℕ) (m : Caps39) (k : ℕ) : ℕ :=
  let p := alwaysP t h m
  (∑ i : Fin h, if i.val ∈ alwaysSlots t m then 0
    else nominalNumerator p (alwaysDegree t m i.val) k) +
    ∑ j ∈ alwaysIndices t m, alwaysCenterNumerator p (j.val+3) k

def fastAlwaysHighAt (t h : ℕ) (m : Caps39) (k : ℕ) : ℕ :=
  let p := alwaysP t h m
  ((List.range h).map (fun i =>
    if i ∈ alwaysSlots t m then 0 else fastNominal p (alwaysDegree t m i) k)).sum +
    ∑ j ∈ alwaysIndices t m, fastAlwaysCenter p (j.val+3) k

theorem fastAlwaysHighAt_eq (t h : ℕ) (m : Caps39) (k : ℕ) :
    fastAlwaysHighAt t h m k = alwaysHighAt t h m k := by
  unfold fastAlwaysHighAt alwaysHighAt
  dsimp only
  simp only [fastNominal_eq,fastAlwaysCenter_eq]
  apply congrArg (fun z : ℕ => z + ∑ j ∈ alwaysIndices t m,
    alwaysCenterNumerator (alwaysP t h m) (j.val+3) k)
  let f := fun i => if i ∈ alwaysSlots t m then 0 else
    nominalNumerator (alwaysP t h m) (alwaysDegree t m i) k
  rw [← Finset.sum_range f]
  change ((List.range h).map f).sum = ∑ i ∈ Finset.range h, f i
  have hh (a : ℕ) : ((List.range a).map f).sum = ∑ i ∈ Finset.range a, f i := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  exact hh h

def alwaysSpecial38 (t h : ℕ) (m : Caps39) : Prop :=
  t = 37 ∧ h = 35 ∧ (alwaysIndices t m).card = 0

instance (t h : ℕ) (m : Caps39) : Decidable (alwaysSpecial38 t h m) :=
  inferInstanceAs (Decidable (t = 37 ∧ h = 35 ∧ (alwaysIndices t m).card = 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem always38FastScore :
    ∀ (t : Fin 38) (extra : Bool) (m : Caps39), 21 ≤ t.val → t.val % 2 = 1 →
      let h := baselineH t.val extra
      let p := alwaysP t.val h m
      let k := alwaysK38 p
      ¬ alwaysSpecial38 t.val h m →
      fastChoose p k*((t.val+1)/2-1) <
        fastAlwaysHighAt t.val h m k + (37-h)*fastChoose (p-2) k +
          caps39High (alwaysMask t.val m) * alwaysGain p k := by decide +kernel

theorem always38Score (t h : ℕ) (m : Caps39)
    (ht21 : 21 ≤ t) (ht38 : t < 38) (hOdd : t%2=1) (hh : h=t-2 ∨ h=t-1)
    (hExc : ¬ alwaysSpecial38 t h m) :
    let p := alwaysP t h m
    let k := alwaysK38 p
    p.choose k*((t+1)/2-1) <
      alwaysHighAt t h m k + (37-h)*(p-2).choose k +
        caps39High (alwaysMask t m) * alwaysGain p k := by
  have haux (b : Bool) (he : baselineH t b = h) :
      let p := alwaysP t h m
      let k := alwaysK38 p
      p.choose k*((t+1)/2-1) <
        alwaysHighAt t h m k + (37-h)*(p-2).choose k +
          caps39High (alwaysMask t m) * alwaysGain p k := by
    have q := always38FastScore ⟨t,ht38⟩ b m ht21 hOdd
    dsimp only at q
    rw [he] at q
    simpa only [fastChoose_eq,fastAlwaysHighAt_eq] using q hExc
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

def clippedAlwaysDegree (t : ℕ) (m : Caps39) (i : ℕ) : ℕ :=
  min 9 (alwaysDegree t m i)

def clipped38Base (m : Caps39) : ℕ :=
  ∑ i : Fin 35, nominalNumerator 35 (clippedAlwaysDegree 37 m i.val) 22

def clipped38FastBase (m : Caps39) : ℕ :=
  ((List.range 35).map (fun i => fastNominal 35 (clippedAlwaysDegree 37 m i) 22)).sum

theorem clipped38FastBase_eq (m : Caps39) : clipped38FastBase m = clipped38Base m := by
  simp only [clipped38FastBase,clipped38Base,fastNominal_eq]
  let f := fun i => nominalNumerator 35 (clippedAlwaysDegree 37 m i) 22
  rw [← Finset.sum_range f]
  change ((List.range 35).map f).sum = ∑ i ∈ Finset.range 35, f i
  have hh (a : ℕ) : ((List.range a).map f).sum = ∑ i ∈ Finset.range a, f i := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ,← ih,List.sum_range_succ]
  exact hh 35

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem clipped38FastCert :
    ∀ m : Caps39, (alwaysIndices 37 m).card=0 →
      fastChoose 35 22*18 < clipped38FastBase m + fastChoose 34 22 ∧
      fastChoose 35 22*18 < clipped38FastBase m + 2*fastChoose 33 22 + 2*capMinGain 35 22 := by
  decide +kernel

theorem clipped38Cert (m : Caps39) (hm : (alwaysIndices 37 m).card=0) :
    (35 : ℕ).choose 22*18 < clipped38Base m + (34 : ℕ).choose 22 ∧
    (35 : ℕ).choose 22*18 < clipped38Base m + 2*(33 : ℕ).choose 22 + 2*capMinGain 35 22 := by
  simpa only [fastChoose_eq,clipped38FastBase_eq] using clipped38FastCert m hm

#print axioms always38FastScore
#print axioms clipped38FastCert
end Wowii384b.Marking
