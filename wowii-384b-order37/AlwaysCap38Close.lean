
import AlwaysCap38Exception

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem canonical_omission_order38 (G : SimpleGraph V) (hc : G.Connected)
    (hshape : CanonicalShape G) (hn : Fintype.card V = 38) (hOdd : Odd (countSet G).card) :
    ∃ T : Finset V, CanOmit G T ∧ ((countSet G).card+1)/2 ≤ T.card := by
  classical
  let t := (countSet G).card
  let h := (highVertices G).card
  by_cases hBig : t ≤ h
  · exact omission_of_high_enough G hBig
  by_cases hSmall : t ≤ 19
  · exact canonical_omission_order38_small G hc hshape hn hSmall
  have hOdd' : t%2=1 := by
    obtain ⟨b,hb⟩ := hOdd
    change t=2*b+1 at hb
    omega
  have ht : t ≤ 38 := by
    rw [←hn]
    exact card_image_le.trans (le_of_eq card_univ)
  have hge : t-2≤h := highVertices_card_ge_countSet_sub_two G
  have hh : h=t-2 ∨ h=t-1 := by omega
  obtain ⟨r⟩ := exists_always_ranked G (by omega) (by omega) (by omega)
  by_cases he : alwaysSpecial38 t h r.mask
  · have h37 : (countSet G).card = 37 := he.1
    rw [h37]
    exact canonical_omission38_exception G hc hshape hn r he
  · exact always_ranked_omission38 G hc hshape hn (by omega) (by omega) hOdd' hh r he

#print axioms canonical_omission_order38
end Wowii384b.Kernel
