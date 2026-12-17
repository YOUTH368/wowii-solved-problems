import Order34Final

namespace Wowii384b.Marking
open Finset

def alwaysK34 (p : ℕ) : ℕ :=
  if p=25 then 15 else if p=27 then 16 else if p=28 ∨ p=29 then 17 else if p=30 then 18 else alwaysK p

theorem alwaysK34_half (p : ℕ) : p-1≤2*alwaysK34 p := by
  unfold alwaysK34
  split <;> try omega
  split <;> try omega
  split
  · rename_i h
    rcases h with h | h <;> omega
  · split <;> first | omega | apply alwaysK_half

def alwaysResidual34 (t h : ℕ) (m : Caps39) : Prop :=
  let c := caps39Code (alwaysMask t m)
  (t=31 ∧ ((h=29 ∧ 62≤c) ∨ (h=30 ∧ 63≤c))) ∨ (t=33 ∧ 60≤c)

instance (t h : ℕ) (m : Caps39) : Decidable (alwaysResidual34 t h m) := by unfold alwaysResidual34; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 19000 in
theorem always34FastScore :
    ∀ (t : Fin 34) (extra : Bool) (m : Caps39), 19≤t.val → t.val%2=1 →
      let h := baselineH t.val extra
      let p := alwaysP t.val h m
      let k := alwaysK34 p
      ¬ alwaysResidual34 t.val h m →
      fastChoose p k*((t.val+1)/2-1) <
        fastAlwaysHighAt t.val h m k + (33-h)*fastChoose (p-2) k +
          caps39High (alwaysMask t.val m) * capMinGain p k := by decide +kernel

#print axioms always34FastScore
end Wowii384b.Marking

