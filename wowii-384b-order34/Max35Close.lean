import Max35Sum
import Near37MixedApply
import AlwaysLow36

namespace Wowii384b.Kernel
open Finset SimpleGraph Wowii384b.Marking
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Max35Profile G} {r : Max35Case}
variable {u : Max35Cone G d r.a} {v : Max35Cone G d r.b}
namespace Max35Frame

theorem close (F : Max35Frame u v) (hV : Fintype.card V=35)
    (hInj : Function.Injective (triangleCount G))
    (hValid : max35Valid r (max35Mask d.m) d.near) :
    ∃ T : Finset V, CanOmit G T ∧ 17<T.card := by
  classical
  obtain ⟨_,_,_,hk,hSigns,hScore⟩ := hValid
  have hp := F.Pcard r rfl rfl
  have hA : max35CenterVal r r.a≤∑ w∈u.marks,F.marginal w := by
    by_cases ha : r.a=0
    · simp [max35CenterVal,ha]
    · have hc : u.c∈F.C := F.mem_C.mpr (Or.inl (u.present ha))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) u.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [max35CenterVal,if_neg ha,fastAlwaysCenter_eq,Max35Cone.marks,sum_singleton,
        ←hp,←u.degree ha,marginal] using h
  have hB : max35CenterVal r r.b≤∑ w∈v.marks,F.marginal w := by
    by_cases hb : r.b=0
    · simp [max35CenterVal,hb]
    · have hc : v.c∈F.C := F.mem_C.mpr (Or.inr (v.present hb))
      have h := alwaysCenter_lower F.P F.L F.C (cutNbrs G) v.c r.k hc (F.center_neighbors hc) F.PC
      simpa only [max35CenterVal,if_neg hb,fastAlwaysCenter_eq,Max35Cone.marks,sum_singleton,
        ←hp,←v.degree hb,marginal] using h
  have hLX : Disjoint (cutNbrs G F.x) F.C :=
    Finset.disjoint_left.mpr (fun _ h h' => Finset.disjoint_left.mp F.PC (F.low_neighbors _ (Or.inl rfl) h) h')
  have hnxP : F.x∉F.P := fun h => F.xLow (mem_sdiff.mp h).1
  have hLow : (F.P.card-2).choose r.k≤F.marginal F.x :=
    alwaysLow_marginal F.P F.C F.L (cutNbrs G) r.k 2 F.x (by simp [L])
      hnxP hLX F.xdeg.ge ((card_le_card inter_subset_right).trans F.xdeg.le)
  have hHigh := F.weighted_high hV hInj hk hSigns
  let A := F.P.card.choose r.k
  let X := (F.P.card-2).choose r.k
  let S := ∑ w∈F.P,F.marginal w
  let S1 := ∑ w∈u.marks,F.marginal w
  let S2 := ∑ w∈v.marks,F.marginal w
  have hNum : (A:ℤ)*17<max35FloorSum r (max35Mask d.m) d.near+max35CountBase r+
      (max35CenterVal r r.a:ℤ)+(max35CenterVal r r.b:ℤ)+(X:ℤ) := by
    simpa only [A,X,hp,fastChoose_eq] using hScore
  have hComb : (A:ℤ)*17<(S:ℤ)+(S1:ℤ)+(S2:ℤ)+(F.marginal F.x:ℤ) := by
    have h1 : (max35CenterVal r r.a:ℤ)≤(S1:ℤ) := by exact_mod_cast hA
    have h2 : (max35CenterVal r r.b:ℤ)≤(S2:ℤ) := by exact_mod_cast hB
    have h3 : (X:ℤ)≤(F.marginal F.x:ℤ) := by exact_mod_cast hLow
    exact hNum.trans_le (add_le_add (add_le_add (add_le_add hHigh h1) h2) h3)
  have hLT : A*17<S+S1+S2+F.marginal F.x := by exact_mod_cast hComb
  have hLC : Disjoint (F.P∪F.C) F.L := by
    apply Finset.disjoint_left.mpr
    intro w hw hL
    have he : w=F.x := mem_singleton.mp hL
    rcases mem_union.mp hw with h | h
    · exact hnxP (he ▸ h)
    · exact F.nxC (he ▸ h)
  exact mixed_always_apply_marginals G F.P F.C F.L r.k 17 F.marginal (by
    intro a ha b hb
    have h1 : a=F.x := mem_singleton.mp ha
    have h2 : b=F.x := mem_singleton.mp hb
    rw [h1,h2]
    exact fun h => G.irrefl (mem_cutNbrs.mp h)) (fun _ _=>le_rfl) (by
    rw [sum_union hLC,sum_union F.PC,C,sum_union F.centers_disjoint,L,sum_singleton]
    change A*17<S+(S1+S2)+F.marginal F.x
    simpa only [add_assoc] using hLT)

end Max35Frame
end Wowii384b.Kernel

