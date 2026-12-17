import H32Sum
import Near37MixedApply
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : H32Profile G} {r : H31Case}
variable {u : H32Cone G d r.a} {v : H32Cone G d r.b}
namespace H32Frame

theorem close (F : H32Frame u v)
    (hValid : h32Valid r (max35Mask d.m) d.near false) :
    ∃ T : Finset V, CanOmit G T ∧ 16<T.card := by
  classical
  obtain ⟨_,_,_,hk,hBa,hBb,hScore⟩ := hValid
  have hp := F.Pcard r rfl rfl
  have hA : h32CenterVal r r.a≤∑ w∈u.marks,F.marginal w := by
    by_cases ha : r.a=0
    · simp [h32CenterVal,ha]
    · have hc : u.c∈F.C := F.mem_C.mpr (Or.inl (u.present ha))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) u.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [h32CenterVal,if_neg ha,fastAlwaysCenter_eq,H32Cone.marks,sum_singleton,
        ←hp,←u.degree ha,marginal] using h
  have hB : h32CenterVal r r.b≤∑ w∈v.marks,F.marginal w := by
    by_cases hb : r.b=0
    · simp [h32CenterVal,hb]
    · have hc : v.c∈F.C := F.mem_C.mpr (Or.inr (v.present hb))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) v.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [h32CenterVal,if_neg hb,fastAlwaysCenter_eq,H32Cone.marks,sum_singleton,
        ←hp,←v.degree hb,marginal] using h
  have hLow : h32LowVal r false≤∑ w∈F.L,F.marginal w := by
    have hN : Disjoint (cutNbrs G F.low.x) F.C :=
      Finset.disjoint_left.mpr (fun _ hN hC=>F.not_low_neighbor F.low.xLow hC hN)
    have hN_P : F.low.x∉F.P := fun h=>F.low.xLow (mem_sdiff.mp h).1
    have h := alwaysLow_marginal F.P F.C F.L (cutNbrs G) r.k 2 F.low.x (mem_singleton_self _)
      hN_P hN F.low.xDeg.ge ((card_le_card inter_subset_right).trans F.low.xDeg.le)
    simpa only [h32LowVal,Bool.false_eq_true,if_false,fastChoose_eq,←hp,L,Low32Shape.L,sum_singleton,marginal] using h
  have hHigh := F.weighted_high hk hBa hBb
  let A := F.P.card.choose r.k
  let X := h32LowVal r false
  let W := ∑ w∈F.L,F.marginal w
  let S := ∑ w∈F.P,F.marginal w
  let S1 := ∑ w∈u.marks,F.marginal w
  let S2 := ∑ w∈v.marks,F.marginal w
  have hNum : (A:ℤ)*16<h32FloorSum r (max35Mask d.m) d.near false+h32CountBase r false+
      (h32CenterVal r r.a:ℤ)+(h32CenterVal r r.b:ℤ)+(X:ℤ) := by
    simpa only [A,X,hp,fastChoose_eq] using hScore
  have hComb : (A:ℤ)*16<(S:ℤ)+(S1:ℤ)+(S2:ℤ)+(W:ℤ) := by
    have h1 : (h32CenterVal r r.a:ℤ)≤(S1:ℤ) := by exact_mod_cast hA
    have h2 : (h32CenterVal r r.b:ℤ)≤(S2:ℤ) := by exact_mod_cast hB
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

end H32Frame
end Wowii384b.Kernel

