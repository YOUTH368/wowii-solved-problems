import HyperTrades
import HyperStrict
noncomputable section
namespace HyperCycles
open Finset
variable {n : Cycles}

def codeg (H : HG n) (i : I n) := (H.filter (fun e => A i ∈ e ∧ B i ∈ e)).card

lemma codeg_formula (x : Bits n) (i : I n) :
    codeg (graph x) i = codeg (pos n) i + if x i.1 then 0 else 1 := by
  have hd := pos_zero_disj.mono_right (matching_sub x)
  have hd' : Disjoint ((pos n).filter (fun e => A i ∈ e ∧ B i ∈ e))
      ((matching x).filter (fun e => A i ∈ e ∧ B i ∈ e)) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [codeg,graph,filter_union,card_union_of_disjoint hd',matching,
    filter_image,card_image_of_injective _ (choiceInj x)]
  congr 1
  have hh : (univ.filter (fun j => A i ∈ selectEdge x j ∧ B i ∈ selectEdge x j)) =
      if x i.1 then ∅ else ({i} : Finset (I n)) := by
    ext j
    rw [mem_filter]
    by_cases h : j = i
    · subst j
      cases he : x i.1 <;> simp [selectEdge,he,not_fixed]
    · cases he : x i.1 <;> simp [choiceA,h]
  rw [hh]
  split <;> simp

theorem codegree_change (x z : Bits n) (i : I n) (hx : x i.1 = false) (hz : z i.1 = true) :
    codeg (graph x) i = codeg (graph z) i + 1 := by
  simp [codeg_formula,hx,hz]

abbrev one (r : ℕ) : Cycles := ⟨1,fun _ => r⟩
theorem single_cost (r : ℕ) (x z : Bits (one r)) (hne : x ≠ z) : cost x z = r+3 := by
  have h : x 0 ≠ z 0 := by
    intro he
    apply hne
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rwa [hi]
  change (∑ j : Fin 1, if x j = z j then 0 else r+3) = r+3
  simp [h]

theorem single_path (r b : ℕ) (x z : Bits (one r)) (hne : x ≠ z) :
    Relation.ReflTransGen (edgeStep b) x z ↔ r+3 ≤ b := by
  constructor
  · intro hp
    have hh := (path_iff _ _ _).mp hp
    by_contra! h
    apply hne
    funext i
    exact congrFun hh ⟨i,h⟩
  · intro hb
    apply Relation.ReflTransGen.single
    rwa [edgeStep,exact_cost,single_cost _ _ _ hne]

theorem single_failure (r u t : ℕ) (x : Bits (one r)) (ht : 0 < t) :
    (HyperPadding.paddedTrade u x true t ↔ t = r+3) ∧
    (HyperPadding.paddedTrade u x false t ↔ r+3 ∣ t) := by
  rw [HyperPadding.all_cancellation_orders,HyperPadding.all_cancellation_orders]
  simp only [one,Fin.sum_univ_one,Fin.forall_fin_one]
  constructor
  · constructor
    · rintro ⟨m,hm,he⟩
      have h := hm trivial
      have hh : m 0 = 0 ∨ m 0 = 1 := by omega
      rcases hh with h0 | h0 <;> simp [h0] at he <;> omega
    · rintro rfl
      exact ⟨fun _ => 1,by simp,by simp⟩
  · constructor
    · rintro ⟨m,_,he⟩; exact ⟨m 0,he.symm⟩
    · rintro ⟨a,ha⟩; exact ⟨fun _ => a,by simp,ha.symm⟩

theorem subset_failure (u t : ℕ) (x : Bits n) (ht : 0 < t) :
    HyperPadding.paddedTrade u x true t ↔
      ∃ J : Finset (Fin n.q), J.Nonempty ∧ ∑ j ∈ J, (n.r j+3) = t := by
  rw [HyperPadding.all_cancellation_orders]
  constructor
  · rintro ⟨m,hm,he⟩
    let J := univ.filter (fun j => m j = 1)
    have hs : ∑ j ∈ J, (n.r j+3) = t := by
      rw [← he,show J = _ from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      have h := hm rfl i
      rcases Nat.eq_zero_or_pos (m i) with hi | hi
      · simp [hi]
      · simp [show m i = 1 by omega]
    refine ⟨J,?_,hs⟩
    by_contra! h
    simp [h] at hs
    omega
  · rintro ⟨J,_,he⟩
    refine ⟨fun j => if j ∈ J then 1 else 0,by intro _ j; dsimp; split <;> simp,?_⟩
    simpa [mul_ite,← sum_filter] using he

end HyperCycles
