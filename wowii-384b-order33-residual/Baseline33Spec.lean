import AlwaysCap34Graph

namespace Wowii384b.Marking
open Finset

def baselineK33 (p : ℕ) : ℕ :=
  if p≤20 then p/2 else
  if p≤23 then p-10 else
  if p≤27 then p-11 else
  if p≤29 then 17 else if p≤31 then p-12 else 20

theorem baselineK33_half (p : ℕ) (hp : p≤32) : p-1≤2*baselineK33 p := by
  unfold baselineK33
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

def baselineResidual33 (t h : ℕ) (m : Caps39) : Prop :=
  let c := caps39Code (alwaysMask t m)
  (t=29 ∧ c=63) ∨
  (t=31 ∧ ((h=29 ∧ 60≤c) ∨ (h=30 ∧ 61≤c))) ∨
  (t=33 ∧ ((h=31 ∧ (c=54 ∨ c=55 ∨ 57≤c)) ∨ (h=32 ∧ 58≤c)))

instance (t h : ℕ) (m : Caps39) : Decidable (baselineResidual33 t h m) := by
  unfold baselineResidual33
  infer_instance

def Baseline33Num (t : ℕ) (extra : Bool) (m : Caps39) : Prop :=
  let h := baselineH t extra
  let p := alwaysP t h m
  let k := baselineK33 p
  ¬ baselineResidual33 t h m →
    fastChoose p k*((t+1)/2-1) <
      fastAlwaysHighAt t h m k+(32-h)*fastChoose (p-2) k+
        caps39High (alwaysMask t m)*capMinGain p k

instance (t : ℕ) (extra : Bool) (m : Caps39) : Decidable (Baseline33Num t extra m) := by
  unfold Baseline33Num
  infer_instance
end Wowii384b.Marking

