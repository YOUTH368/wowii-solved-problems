/- SPDX-License-Identifier: MIT -/
import UniversalPriceEdges
namespace AssignmentPrices
variable {C E V : Type} [DecidableEq C]

theorem parentLists_sound (dst : E→C) (es : List E) (cs : List C)
    (ps : List (C×Option E)) (hm : ps∈parentLists dst es cs) :
    ∀ q∈ps,∀ e,q.2=some e→e∈es ∧ dst e=q.1 := by
  induction cs generalizing ps with
  | nil=>have h : ps=[] := by simpa [parentLists] using hm
         subst ps; simp
  | cons c cs ih=>
    obtain ⟨p,hp,hh⟩ := List.mem_flatMap.mp hm
    obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp hh
    intro q hq e he
    rcases List.mem_cons.mp hq with rfl|hq
    · exact (incomingChoices_mem _ _ _ _).mp hp e he
    · exact ih rest hr q hq e he

theorem decodeParent_sound (dst : E→C) (es : List E) (ps : List (C×Option E))
    (h : ∀ q∈ps,∀ e,q.2=some e→e∈es ∧ dst e=q.1) (c : C) (e : E)
    (he : decodeParent ps c=some e) : e∈es ∧ dst e=c := by
  induction ps with
  | nil=>simp [decodeParent] at he
  | cons q qs ih=>
    obtain ⟨d,p⟩ := q
    by_cases hc : c=d
    · subst d
      exact h (c,p) List.mem_cons_self e (by simpa [decodeParent] using he)
    · exact ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)) (by simpa [decodeParent,hc] using he)

omit [DecidableEq C] in
theorem evalParent_abs_bound (src : E→C) (w : E→Int) (p : C→Option E)
    (W : Nat) (hw : ∀ c e,p c=some e→(w e).natAbs≤W)
    (fuel : Nat) (c : C) : (evalParent src w p fuel c).natAbs≤fuel*W := by
  induction fuel generalizing c with
  | zero=>simp [evalParent]
  | succ n ih=>
    cases hp : p c with
    | none=>simp [evalParent,hp]
    | some e=>
      rw [evalParent,hp,Nat.succ_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add (ih (src e)) (hw c e hp))

theorem parentPrices_abs_bound (src dst : E→C) (w : E→Int)
    (cs : List C) (es : List E) (W : Nat) (hw : ∀ e∈es,(w e).natAbs≤W)
    (p : C→Int) (hp : p∈parentPrices src dst w cs es) (c : C) :
    (p c).natAbs≤cs.length*W := by
  obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hp
  exact evalParent_abs_bound src w (decodeParent ps) W
    (fun d e he=>hw e (decodeParent_sound dst es ps (parentLists_sound dst es cs ps hps) d e he).1) _ _

/-- All candidates, including cyclic extra parent choices, have uniformly
bounded coefficient magnitude (linear in number of categories and original
cost magnitude). This is a magnitude bound, not a bit-runtime theorem. -/
theorem universalPriceCandidates_abs_bound (cost : V→C→Int) (vs : List V) (cs : List C)
    (H : Nat) (hcost : ∀ v∈vs,∀ c∈cs,(cost v c).natAbs≤H)
    (p : C→Int) (hp : p∈universalPriceCandidates cost vs cs) (c : C) :
    (p c).natAbs≤cs.length*(2*H) := by
  apply parentPrices_abs_bound priceSrc priceDst (priceWeight cost) cs (universalPriceEdges vs cs) (2*H) _ p hp c
  intro e he
  obtain ⟨hv,hs,ht,_⟩ := (universalPriceEdges_mem vs cs e).mp he
  have h₁:= hcost e.1 (hv) (priceDst e) ht
  have h₂:= hcost e.1 (hv) (priceSrc e) hs
  exact Nat.le_trans (Int.natAbs_sub_le _ _) (by omega)

#print axioms parentLists_sound
#print axioms decodeParent_sound
#print axioms evalParent_abs_bound
#print axioms parentPrices_abs_bound
#print axioms universalPriceCandidates_abs_bound
end AssignmentPrices
