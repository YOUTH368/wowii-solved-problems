/- SPDX-License-Identifier: MIT -/
import CyclePathSplit
set_option warningAsError true
namespace EPGHole

theorem pathEdges_ofFn {V : Type*} (n : ℕ) (f : Fin (n+1) → V) :
    pathEdges (List.ofFn f) =
      List.ofFn (fun i : Fin n => (f i.castSucc, f i.succ)) := by
  induction n with
  | zero => simp [List.ofFn_succ, pathEdges]
  | succ n ih =>
    rw [List.ofFn_succ]
    have h : pathEdges (f 0 :: List.ofFn (fun i : Fin (n+1) => f i.succ)) =
        (f 0,f (Fin.succ 0)) :: pathEdges (List.ofFn (fun i : Fin (n+1) => f i.succ)) := by
      rw [List.ofFn_succ]
      rfl
    rw [h, ih, List.ofFn_succ]
    congr 1

variable {m : ℕ} [Fact (m+1).Prime]
abbrev R (m : ℕ) := ZMod (m+1)

/-- The cycle is cut at the selected edge u→u+d. -/
def primeWalk (u d : R m) (i : Fin (m+1)) : R m := u+d+(i.val : R m)*d

def primePath (u d : R m) : List (R m) := List.ofFn (primeWalk u d)

theorem primeWalk_injective (u d : R m) (hd : d ≠ 0) :
    Function.Injective (primeWalk u d) := by
  intro i j h
  have hh : (i.val : R m)*d = (j.val : R m)*d := add_left_cancel h
  have hcast := mul_right_cancel₀ hd hh
  apply Fin.ext
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using hv

theorem primePath_nodup (u d : R m) (hd : d ≠ 0) : (primePath u d).Nodup :=
  List.nodup_ofFn.mpr (primeWalk_injective u d hd)

theorem primePath_count (u d : R m) (hd : d ≠ 0) (v : R m) :
    (primePath u d).count v = 1 := by
  have hb : Function.Bijective (primeWalk u d) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨primeWalk_injective u d hd, by simp [R,ZMod.card]⟩
  obtain ⟨i,hi⟩ := hb.2 v
  rw [(primePath_nodup u d hd).count]
  exact if_pos (List.mem_ofFn.mpr ⟨i,hi⟩)

theorem primeWalk_last (u d : R m) : primeWalk u d (Fin.last m) = u := by
  have h : ((m : ℕ) : R m) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_self (m+1))
  unfold primeWalk
  simp only [Fin.val_last]
  calc
    u + d + (m : R m) * d = u + ((m : R m)+1)*d := by ring
    _ = u := by rw [h,zero_mul,add_zero]

theorem primeWalk_first (u d : R m) : primeWalk u d 0 = u+d := by simp [primeWalk]

theorem primeWalk_step (u d : R m) (i : Fin m) :
    primeWalk u d i.succ = primeWalk u d i.castSucc+d := by
  simp only [primeWalk,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

/-- Every canonical directed length-d edge occurs exactly in its position in
the path plus the removed edge. -/
theorem prime_cycle_edges (u d : R m) :
    pathEdges (primePath u d) ++ [(u,u+d)] =
      List.ofFn (fun i : Fin (m+1) => (primeWalk u d i, primeWalk u d i + d)) := by
  rw [primePath,pathEdges_ofFn,List.ofFn_succ_last]
  rw [primeWalk_last]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  rw [primeWalk_step]

/-- Actual prime cyclic length graph: two near-perfect alternating
matchings cover the spanning path, cut at u→u+d. -/
theorem prime_cycle_near_split (u d : R m) (hd : d ≠ 0)
    (he : m%2=0) :
    Near (pairedEdges (primePath u d)) u ∧
    Near (pairedEdges (primePath u d).tail) (u+d) ∧
    (pathEdges (primePath u d)).Perm
      (pairedEdges (primePath u d) ++ pairedEdges (primePath u d).tail) := by
  have hn := primePath_nodup u d hd
  have hc := primePath_count u d hd
  have hlen : (primePath u d).length = m+1 := by simp [primePath]
  have hne : primePath u d ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hl : (primePath u d).getLast hne = u := by
    have hne' : List.ofFn (primeWalk u d) ≠ [] := hne
    have hh := List.getLast_ofFn (f := primeWalk u d) hne'
    apply hh.trans
    convert primeWalk_last u d using 2; apply Fin.ext; simp
  have hhead : primePath u d = (u+d) :: (primePath u d).tail := by
    unfold primePath
    rw [List.ofFn_succ, primeWalk_first]
    rfl
  refine ⟨?_,?_,path_split _⟩
  · have hh := first_near _ hn (by rw [hlen]; omega) hc hne
    rw [hl] at hh
    exact hh
  · apply tail_near
    · rw [←hhead]; exact hn
    · have hh := congrArg List.length hhead
      simp only [List.length_cons] at hh
      omega
    · rw [←hhead]; exact hc

#print axioms pathEdges_ofFn
#print axioms primeWalk_injective
#print axioms primePath_count
#print axioms primeWalk_last
#print axioms prime_cycle_edges
#print axioms prime_cycle_near_split
end EPGHole
