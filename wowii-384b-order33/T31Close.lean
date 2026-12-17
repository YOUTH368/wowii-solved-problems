import T31Sum

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {extra : Bool} {d : T31Profile G extra} {r : H31Case}
variable {u : T31Cone G d r.a}
namespace T31Frame

theorem close (F : T31Frame u)
    (hInject : extra=false → Set.InjOn (triangleCount G) (highVertices G:Set V))
    (hValid : t31Valid extra d.upper r d.near) :
    ∃ T : Finset V, CanOmit G T ∧ 15<T.card := by
  classical
  obtain ⟨_,_,hTrue,hk,hBa,hHalf,hScore⟩ := hValid
  have hp := F.Pcard
  have hA : t31CenterVal extra r≤∑ w∈F.C,F.marginal w := by
    by_cases ha : r.a=0
    · simp [t31CenterVal,ha]
    · have hc := F.mark_present ha
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) u.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [t31CenterVal,if_neg ha,fastAlwaysCenter_eq,C,T31Cone.marks,sum_singleton,
        ←hp,←u.degree ha,marginal] using h
  have hLowW (bound : ℕ) (w : V) (hw : w∈F.L)
      (hbound : ((highVertices G)∩cutNbrs G w).card≤bound) :
      (F.P.card-bound).choose r.k≤F.marginal w := by
    have hwLow := F.L_low w hw
    have hd : Disjoint (cutNbrs G w) F.C :=
      Finset.disjoint_left.mpr (fun _ hN hC=>F.not_low_neighbor hwLow hC hN)
    have hM : (F.P∩cutNbrs G w).card≤bound :=
      (card_le_card ((fun _ h=>mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩))).trans hbound
    exact alwaysLow_marginal F.P F.C F.L (cutNbrs G) r.k bound w hw
      (fun h=>hwLow (mem_sdiff.mp h).1) hd (F.L_deg w hw) hM
  have hLow1 : F.L1.card*(F.P.card-2).choose r.k≤∑ w∈F.L1,F.marginal w := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum fun w hw=>hLowW 2 w (mem_union_left _ hw) (F.L1_bound w hw))
  have hLow2 : F.L2.card*(F.P.card-1).choose r.k≤∑ w∈F.L2,F.marginal w := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum fun w hw=>hLowW 1 w (mem_union_right _ hw) (F.L2_bound w hw))
  have h2 : 2≤F.P.card := by
    rw [hp]; unfold t31P t31H; split <;> split <;> omega
  have hBonus := pair_bonus_dominates F.P.card r.k h2 (by rw [hp]; exact hHalf)
  have hLow : t31LowVal extra r≤∑ w∈F.L,F.marginal w := by
    rw [t31LowVal,fastChoose_eq,←hp,L,sum_union F.L_disj]
    calc
      _ ≤ (F.L1.card+2*F.L2.card)*(F.P.card-2).choose r.k :=
        Nat.mul_le_mul_right _ F.L_card_weighted
      _ = F.L1.card*(F.P.card-2).choose r.k+F.L2.card*(2*(F.P.card-2).choose r.k) := by rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm 2]
      _ ≤ _ := add_le_add hLow1 ((Nat.mul_le_mul_left _ hBonus).trans hLow2)
  have hHigh := F.weighted_high hTrue hInject hk hBa
  let A := F.P.card.choose r.k
  let X := t31LowVal extra r
  let W := ∑ w∈F.L,F.marginal w
  let S := ∑ w∈F.P,F.marginal w
  let S1 := ∑ w∈F.C,F.marginal w
  have hNum : (A:ℤ)*15<t31FloorSum extra d.upper r d.near+t31CountBase r+
      (t31CenterVal extra r:ℤ)+(X:ℤ) := by
    simpa only [A,X,hp,fastChoose_eq] using hScore
  have hComb : (A:ℤ)*15<(S:ℤ)+(S1:ℤ)+(W:ℤ) := by
    have h1 : (t31CenterVal extra r:ℤ)≤(S1:ℤ) := by exact_mod_cast hA
    have h3 : (X:ℤ)≤(W:ℤ) := by exact_mod_cast hLow
    exact hNum.trans_le (add_le_add (add_le_add hHigh h1) h3)
  have hLT : A*15<S+S1+W := by exact_mod_cast hComb
  have hLC : Disjoint (F.P∪F.C) F.L := by
    apply Finset.disjoint_left.mpr
    intro w hw hL
    rcases mem_union.mp hw with hp | hc
    · exact F.L_low w hL (mem_sdiff.mp hp).1
    · exact F.L_low w hL (F.C_high hc)
  exact mixed_always_apply_marginals G F.P F.C F.L r.k 15 F.marginal F.L_ind
    (fun _ _=>le_rfl) (by rw [sum_union hLC,sum_union F.PC]; exact hLT)

end T31Frame
end Wowii384b.Kernel

