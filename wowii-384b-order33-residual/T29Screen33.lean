import Order33Final

namespace Wowii384b.Marking
open Finset

def t29Degree33 (i : ℕ) : ℕ :=
  if i=27 then 3 else if i=25 then 9 else caps39Degree (fun _=>true) i

theorem t29_degree_bounds33 :
    ∀ i : Fin 28, 3≤t29Degree33 i.val ∧ t29Degree33 i.val≤9 := by decide +kernel

def t29Score33 (h : ℕ) : ℕ :=
  ((List.range h).map (fun i=>fastNominal h (t29Degree33 i) 16)).sum +
    (32-h)*fastChoose (h-2) 16

theorem t29_score_28_33 : fastChoose 28 16*14<t29Score33 28 := by decide +kernel

theorem t29_score_27_33 : fastChoose 27 16*14<t29Score33 27+2*155584 := by decide +kernel

theorem t29_pair_profit_33 : 2*fastChoose 25 16+2*155584≤fastChoose 26 16 := by decide +kernel

theorem t29_fixed_gain_aux33 : ∀ (d : Fin 10), 3≤d.val →
    fastNominal 27 d.val 16+155584≤fastCapOne 27 d.val 16 := by decide +kernel

theorem t29_fixed_mono_aux33 : ∀ (p : Fin 2) (d : Fin 10), 3≤d.val →
    fastNominal (p.val+27) d.val 16≤fastCapOne (p.val+27) d.val 16 := by decide +kernel

theorem t29_available_baseline33 (p d g : ℕ) (hp : p=27 ∨ p=28) (hd : 3≤d ∧ d≤9) :
    nominalNumerator p d 16≤availableSlotWeight p d 16 g := by
  have he := t29_fixed_mono_aux33 ⟨p-27,by omega⟩ ⟨d,by omega⟩ hd.1
  dsimp only at he
  rw [show p-27+27=p by omega,fastNominal_eq,fastCapOne_eq] at he
  unfold availableSlotWeight
  split
  · exact he.trans (by unfold oneFixedNumerator; omega)
  · split
    · exact he
    · exact le_rfl

theorem t29_available_gain33 (d g : ℕ) (hd : 3≤d ∧ d≤9) (hg : 1≤g) :
    nominalNumerator 27 d 16+155584≤availableSlotWeight 27 d 16 g := by
  have he := t29_fixed_gain_aux33 ⟨d,by omega⟩ hd.1
  dsimp only at he
  rw [fastNominal_eq,fastCapOne_eq] at he
  unfold availableSlotWeight
  split
  · exact he.trans (by unfold oneFixedNumerator; omega)
  · split
    · exact he
    · omega

end Wowii384b.Marking

