import H31Sum
import Near37MixedApply
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H31Profile G} {r : H31Case}
variable {u : H31Cone G d r.a} {v : H31Cone G d r.b}
namespace H31Frame

theorem close (F : H31Frame u v)
    (hInj : Set.InjOn (triangleCount G) (highVertices G:Set V))
    (hValid : h31Valid r (max35Mask d.m) d.near F.low.pair) :
    ∃ T : Finset V, CanOmit G T ∧ 16<T.card := by
  classical
  obtain ⟨_,_,_,_,_,hk,hBa,hBb,hScore⟩ := hValid
  have hp := F.Pcard r rfl rfl
  have hA : h31CenterVal r r.a≤∑ w∈u.marks,F.marginal w := by
    by_cases ha : r.a=0
    · simp [h31CenterVal,ha]
    · have hc : u.c∈F.C := F.mem_C.mpr (Or.inl (u.present ha))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) u.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [h31CenterVal,if_neg ha,fastAlwaysCenter_eq,H31Cone.marks,sum_singleton,
        ←hp,←u.degree ha,marginal] using h
  have hB : h31CenterVal r r.b≤∑ w∈v.marks,F.marginal w := by
    by_cases hb : r.b=0
    · simp [h31CenterVal,hb]
    · have hc : v.c∈F.C := F.mem_C.mpr (Or.inr (v.present hb))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) v.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [h31CenterVal,if_neg hb,fastAlwaysCenter_eq,H31Cone.marks,sum_singleton,
        ←hp,←v.degree hb,marginal] using h
  let bound := if F.low.pair then 1 else 2
  have hLowW (w : V) (hw : w∈F.L) :
      (F.P.card-bound).choose r.k≤F.marginal w := by
    have hwLow := F.low.L_low w hw
    have hd : Disjoint (cutNbrs G w) F.C :=
      Finset.disjoint_left.mpr (fun _ hN hC=>F.not_low_neighbor hwLow hC hN)
    exact alwaysLow_marginal F.P F.C F.L (cutNbrs G) r.k bound w hw
      (fun h=>hwLow (mem_sdiff.mp h).1) hd (F.low_L_degree hw).ge (F.low_fixed_degree_bound hw)
  have hLowSum : (∑ _w∈F.L,(F.P.card-bound).choose r.k)≤∑ w∈F.L,F.marginal w :=
    sum_le_sum hLowW
  have hLow : h31LowVal r F.low.pair≤∑ w∈F.L,F.marginal w := by
    rw [sum_const,smul_eq_mul,F.low_L_part] at hLowSum
    by_cases hp' : F.low.pair=true
    · simpa only [h31LowVal,fastChoose_eq,←hp,bound,if_pos hp',Nat.one_mul] using hLowSum
    · simpa only [h31LowVal,fastChoose_eq,←hp,bound,if_neg hp'] using hLowSum
  have hHigh := F.weighted_high hInj hk hBa hBb
  let A := F.P.card.choose r.k
  let X := h31LowVal r F.low.pair
  let W := ∑ w∈F.L,F.marginal w
  let S := ∑ w∈F.P,F.marginal w
  let S1 := ∑ w∈u.marks,F.marginal w
  let S2 := ∑ w∈v.marks,F.marginal w
  have hNum : (A:ℤ)*16<h31FloorSum r (max35Mask d.m) d.near F.low.pair+h31CountBase r F.low.pair+
      (h31CenterVal r r.a:ℤ)+(h31CenterVal r r.b:ℤ)+(X:ℤ) := by
    simpa only [A,X,hp,fastChoose_eq] using hScore
  have hComb : (A:ℤ)*16<(S:ℤ)+(S1:ℤ)+(S2:ℤ)+(W:ℤ) := by
    have h1 : (h31CenterVal r r.a:ℤ)≤(S1:ℤ) := by exact_mod_cast hA
    have h2 : (h31CenterVal r r.b:ℤ)≤(S2:ℤ) := by exact_mod_cast hB
    have h3 : (X:ℤ)≤(W:ℤ) := by exact_mod_cast hLow
    exact hNum.trans_le (add_le_add (add_le_add (add_le_add hHigh h1) h2) h3)
  have hLT : A*16<S+S1+S2+W := by exact_mod_cast hComb
  have hLC : Disjoint (F.P∪F.C) F.L := by
    apply Finset.disjoint_left.mpr
    intro w hw hL
    rcases mem_union.mp hw with hp | hc
    · exact F.low.L_low w hL (mem_sdiff.mp hp).1
    · exact F.low.L_low w hL (F.C_high hc)
  exact mixed_always_apply_marginals G F.P F.C F.L r.k 16 F.marginal F.low.L_ind
    (fun _ _=>le_rfl) (by
    rw [sum_union hLC,sum_union F.PC,C,sum_union F.centers_disjoint]
    change A*16<S+(S1+S2)+W
    simpa only [add_assoc] using hLT)

end H31Frame
end Wowii384b.Kernel

