/- SPDX-License-Identifier: MIT -/
namespace Wowii384b.Kernel
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the remaining actual canonical (33,31,29) branch, there are at
most three reachable maximum colorings via degree-four single flips. -/
theorem odd_t31_h29_d4_no_four_reachable_cuts
    (G : SimpleGraph V) (hc : G.Connected) (hShape : CanonicalShape G)
    (hn : Fintype.card V=33) (hh : (highVertices G).card=29)
    (ht : (countSet G).card=31) (hF : Fails G)
    (c : OddMaxColoring G) (f : Fin 4 ↪ OddMaxColoring G)
    (hfR : ∀ i, (oddD4FlipGraph G).Reachable c (f i)) : False := by
  classical
  have h2 := odd_t31_h29_d4_mobile_card_le_two G hc hShape hn hh ht hF c
  let M := oddD4Mobile G c
  have hBound : ∃ b : Bool, ∃ S : Finset (Finset V), S.card≤3 ∧
      ∀ e, (oddD4FlipGraph G).Reachable c e → oddD4State G c e b∈S := by
    by_cases hs : M.card≤1
    · refine ⟨true,M.powerset,?_,fun e _=>mem_powerset.mpr (oddD4State_sub G c e true)⟩
      rw [card_powerset]
      exact (Nat.pow_le_pow_right (by decide) hs).trans (by decide)
    have hM2 : M.card=2 := by change M.card≤2 at h2; omega
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [hM2]; decide : 0<M.card)
    rcases oddD4_mobile_has_companion_or_card_le_one G c hv with ⟨d,hDR,w,hw,hvD,hne⟩|h
    · obtain ⟨b,hL⟩ : ∃ b, (highSide G d.1 b).card=15 := by
        rcases odd_maxcut_15_14 G hF hh ht d.1 d.2 true with ⟨h,_⟩|⟨_,h⟩
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩
      have hTie := odd_t31_h29_d4ties_eq_fragiles G hc hShape hn hh ht hF d.1 d.2 b hL
      have hIn (u : V) (hu : u∈oddD4Ties G d.1) : u∈oddD4State G c d b := by
        have hm := mem_oddD4Mobile.mpr ⟨d,hDR,hu⟩
        have hs := (mem_filter.mp (mem_filter.mp (hTie ▸ hu)).1).1
        exact mem_filter.mpr ⟨hm,(highSide_mem.mp hs).2⟩
      have hState2 : (oddD4State G c d b).card=2 := by
        have hUp := (card_le_card (oddD4State_sub G c d b)).trans_eq hM2
        have hDown := one_lt_card.mpr ⟨w,hIn w hw,v,hIn v hvD,hne⟩
        omega
      have hFixed := oddD4State_card_add_fixed G c d b hDR
      rw [hState2,hL] at hFixed
      have hFixed13 : (highSide G c.1 b\M).card=13 := by
        change 2+(highSide G c.1 b\M).card=15 at hFixed
        omega
      refine ⟨b,M.powerset.erase ∅,?_,?_⟩
      · rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,hM2]
        decide
      · intro e hER
        have hAdd := oddD4State_card_add_fixed G c e b hER
        change (oddD4State G c e b).card+(highSide G c.1 b\M).card=_ at hAdd
        rw [hFixed13] at hAdd
        have hNe : oddD4State G c e b≠∅ := by
          intro he
          rw [he,card_empty] at hAdd
          rcases odd_maxcut_15_14 G hF hh ht e.1 e.2 b with ⟨h,_⟩|⟨h,_⟩ <;> omega
        exact mem_erase.mpr ⟨hNe,mem_powerset.mpr (oddD4State_sub G c e b)⟩
    · exact (hs h).elim
  obtain ⟨b,S,hSc,hS⟩ := hBound
  let I := (Finset.univ : Finset (Fin 4)).image (fun i=>oddD4State G c (f i) b)
  have hi : Function.Injective (fun i=>oddD4State G c (f i) b) :=
    fun {i j} h=>f.injective (oddD4State_inj G c (f i) (f j) b (hfR i) (hfR j) h)
  have hIc : I.card=4 := by
    change (Finset.univ.image (fun i=>oddD4State G c (f i) b)).card=4
    rw [card_image_of_injective _ hi]
    decide
  have hIS : I⊆S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hS (f i) (hfR i)
  have h := card_le_card hIS
  omega

#print axioms odd_t31_h29_d4_no_four_reachable_cuts
end Wowii384b.Kernel
