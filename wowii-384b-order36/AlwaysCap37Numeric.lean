
import AlwaysCap38Close

namespace Wowii384b.Marking
open Finset

def alwaysK37 (p : ℕ) : ℕ := if p = 33 then 20 else alwaysK p

theorem alwaysK37_half (p : ℕ) : p-1 ≤ 2*alwaysK37 p := by
  unfold alwaysK37
  split
  · omega
  · exact alwaysK_half p

def alwaysResidual37 (t h : ℕ) (m : Caps39) : Prop :=
  t=37 ∧ (h=35 ∨ h=36) ∧
    (caps39Code (alwaysMask t m)=62 ∨ caps39Code (alwaysMask t m)=63)

instance (t h : ℕ) (m : Caps39) : Decidable (alwaysResidual37 t h m) :=
  inferInstanceAs (Decidable (t=37 ∧ (h=35 ∨ h=36) ∧
    (caps39Code (alwaysMask t m)=62 ∨ caps39Code (alwaysMask t m)=63)))

def alwaysLeaf37 (t h : ℕ) (m : Caps39) : Prop :=
  t=35 ∧ h=33 ∧ (alwaysIndices t m).card=0

instance (t h : ℕ) (m : Caps39) : Decidable (alwaysLeaf37 t h m) :=
  inferInstanceAs (Decidable (_ ∧ _))

def always37Sponsors (t h : ℕ) (m : Caps39) : ℕ :=
  if alwaysLeaf37 t h m then 1 else caps39High (alwaysMask t m)

theorem always37Pool_large (t h : ℕ) (m : Caps39) (ht19 : 19 ≤ t) (hh : t-2 ≤ h) :
    11 ≤ alwaysP t h m := by
  have hc := card_le_univ (alwaysIndices t m)
  rw [Fintype.card_fin] at hc
  unfold alwaysP
  omega


def always37Gain (t p k : ℕ) : ℕ :=
  if t≤36 then capMinGain p k else alwaysGain p k

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem caps39_below34 :
    ∀ (m : Caps39) (i : Fin 34), caps39Degree m i.val ≤ 9 := by decide +kernel

theorem always37Gain_le (t p k i : ℕ) (m : Caps39) (ht : t<40) :
    always37Gain t p k ≤ oneFixedNumerator p (alwaysDegree t m i) k -
      nominalNumerator p (alwaysDegree t m i) k := by
  have hd := (alwaysDegree_bounds t i m ht).1
  unfold always37Gain
  split
  · rename_i hT
    apply capMinGain_le p k _ hd
    unfold alwaysDegree
    split
    · rename_i hi
      exact caps39_below34 m ⟨i,by omega⟩
    · decide
  · exact alwaysGain_le p k _ hd (alwaysDegree_bounds t i m ht).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
theorem always37FastScore :
    ∀ (t : Fin 38) (extra : Bool) (m : Caps39), 19 ≤ t.val → t.val % 2 = 1 →
      let h := baselineH t.val extra
      let p := alwaysP t.val h m
      let k := alwaysK37 p
      ¬ alwaysResidual37 t.val h m →
      fastChoose p k*((t.val+1)/2-1) <
        fastAlwaysHighAt t.val h m k + (36-h)*fastChoose (p-2) k +
          always37Sponsors t.val h m * always37Gain t.val p k := by decide +kernel

theorem always37Score (t h : ℕ) (m : Caps39)
    (ht19 : 19 ≤ t) (ht38 : t < 38) (hOdd : t%2=1) (hh : h=t-2 ∨ h=t-1)
    (hExc : ¬ alwaysResidual37 t h m) :
    let p := alwaysP t h m
    let k := alwaysK37 p
    p.choose k*((t+1)/2-1) <
      alwaysHighAt t h m k + (36-h)*(p-2).choose k +
        always37Sponsors t h m * always37Gain t p k := by
  have haux (b : Bool) (he : baselineH t b = h) :
      let p := alwaysP t h m
      let k := alwaysK37 p
      p.choose k*((t+1)/2-1) <
        alwaysHighAt t h m k + (36-h)*(p-2).choose k +
          always37Sponsors t h m * always37Gain t p k := by
    have q := always37FastScore ⟨t,ht38⟩ b m ht19 hOdd
    dsimp only at q
    rw [he] at q
    simpa only [fastChoose_eq,fastAlwaysHighAt_eq] using q hExc
  exact hh.elim (fun h => haux false (by simp [baselineH,h]))
    (fun h => haux true (by unfold baselineH; simp only [if_true]; omega))

#print axioms always37FastScore
end Wowii384b.Marking
