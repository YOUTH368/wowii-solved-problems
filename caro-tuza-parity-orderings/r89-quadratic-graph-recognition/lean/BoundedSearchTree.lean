/- SPDX-License-Identifier: MIT -/
import CertifiedDeletionSearch

namespace CertifiedDeletion
variable {V : Type} [BEq V]

/-- Number of all nodes in the unpruned tree, which dominates a
short-circuiting search. It counts oracle calls, not bit operations. -/
def treeNodes (oracle : List V→Option (List V)) : Nat→List V→Nat
  | 0,_ => 1
  | k+1,vs => match oracle vs with
    | none => 1
    | some w => 1+(w.map (fun x=>treeNodes oracle k (deleteOne vs x))).sum

theorem sum_bound {A : Type} (xs : List A) (f : A→Nat) (b : Nat)
    (h : ∀ x∈xs,f x≤b) : (xs.map f).sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun a ha=> h a (List.mem_cons_of_mem _ ha))
    omega

theorem treeNodes_bound (oracle : List V→Option (List V)) (b : Nat)
    (hb : 1≤b) (ho : ∀ vs w,oracle vs=some w → w.length≤b)
    (k : Nat) (vs : List V) : treeNodes oracle k vs≤(k+1)*b^k := by
  induction k generalizing vs with
  | zero => simp [treeNodes]
  | succ k ih =>
    unfold treeNodes
    cases he : oracle vs with
    | none =>
      have hpos : 0<b^(k+1) := Nat.pow_pos (by omega)
      exact Nat.le_trans (by omega : 1≤b^(k+1)) (Nat.le_mul_of_pos_left _ (by omega))
    | some w =>
      have hsum := sum_bound w (fun x=>treeNodes oracle k (deleteOne vs x)) ((k+1)*b^k)
        (fun x _=> ih _)
      have hmul := Nat.mul_le_mul_right ((k+1)*b^k) (ho vs w he)
      have hp : 1≤b^(k+1) := Nat.pow_pos (by omega)
      have hEq : b*((k+1)*b^k)=(k+1)*b^(k+1) := by
        simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]
      rw [hEq] at hmul
      have h := Nat.le_trans hsum hmul
      change 1+(w.map (fun x=>treeNodes oracle k (deleteOne vs x))).sum ≤ _
      rw [show k+1+1=(k+1)+1 from rfl,Nat.add_mul,Nat.one_mul]
      omega

#print axioms sum_bound
#print axioms treeNodes_bound
end CertifiedDeletion
