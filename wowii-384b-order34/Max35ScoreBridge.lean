import Max35FloorLemma
import Max35RescueBridge
import AffineMulti35
namespace Wowii384b.Marking
open Finset
variable {V : Type*} [DecidableEq V]

theorem max35_score_slot (P C L U : Finset V) (N D : V → Finset V)
    (w : V) (k d : ℕ) (bad : Bool) (hw : w∈P) (hPC : Disjoint P C)
    (hSub : ∀ v, D v⊆N v)
    (hLink : ∀ v c, c∈C → c∈D v → N c⊆insert v (N v))
    (hSelf : w∉D w) (hD : 1≤d ∧ d≤P.card-1 ∧ d≤(D w).card)
    (hU : U⊆D w) (hUP : Disjoint U P)
    (hp : 31≤P.card ∧ P.card≤33) (hk : 19≤k ∧ k≤21) (hd : d≤11)
    (hRes : bad=true → 2>U.card → ∃ c f : V, c∈C ∧ c∈N w ∧
      N c⊆insert w ({f}∪N w) ∧ f∈P ∧ f≠w ∧ f∉N w ∧ w∉N w ∧
      N w⊆P∪insert c U ∧ c∉U ∧ d≤((N w).erase c).card) :
    max35Score P.card k d U.card bad≤
      ((P.powersetCard k).filter (fun K => w∈alwaysOmit N L C K)).card := by
  classical
  have hL := available_slot_marginal P C L U N D w k d hw hPC hSub hLink hSelf hD hU hUP
  have hNum := max35_num_rows P.card k d hp hk hd
  by_cases hHigh : 2≤U.card
  · simpa only [max35Score,availableSlotWeight,if_pos hHigh,fastGuarded_eq] using hL
  · cases bad
    · simpa only [max35Score,availableSlotWeight,if_neg hHigh,Bool.false_eq_true,if_false,Nat.add_zero,hNum.1,hNum.2.1] using hL
    · obtain ⟨c,f,hc,hcN,hCf,hfP,hfw,hfN,hwN,hCover,hcU,hCard⟩ :=
        hRes rfl (by omega)
      have hSafe (a : V) (ha : a∈U) (K : Finset V) (hK : K⊆P) (hwK : w∈K)
          (hs : (N w\(K∪C)).card≤1) : capSafe N C (K∪C) a := by
        by_cases haC : a∈C
        · exact capSafe_of_link N C (K∪C) w a (mem_union_left _ hwK) haC (hLink w a haC (hU ha)) hs
        · exact Or.inl fun hh => (mem_union.mp hh).elim
            (fun hh => Finset.disjoint_left.mp hUP ha (hK hh)) haC
      have h := conditional_cap_exact_blocker P C L U N w c f k d hw hc hPC hcN hCf
        hfP hfw hfN hwN hCover (hU.trans (hSub w)) hcU hSafe hCard hD.1
      by_cases h1 : U.card=1
      · simpa only [max35Score,if_neg hHigh,if_pos h1,if_neg (show U.card≠0 by omega),
          if_true,hNum.1,hNum.2.1,hNum.2.2.1,hNum.2.2.2] using h
      · have h0 : U.card=0 := by omega
        simpa only [max35Score,if_neg hHigh,if_neg h1,if_pos h0,
          if_true,hNum.1,hNum.2.1,hNum.2.2.1,hNum.2.2.2] using h

#print axioms max35_score_slot
end Wowii384b.Marking

