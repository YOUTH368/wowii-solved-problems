/- SPDX-License-Identifier: MIT -/
import OddEPGLengthPartition
set_option warningAsError true
namespace OddEPG
open Set EPGHole EPGOrbit

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Reorient a given unordered edge using its designated positive difference. -/
def orientPair (d : G) (e : Edge G) : Edge G :=
  if e.2-e.1=d then e else e.swap

theorem orientPair_incidence (d : G) (e : Edge G) (v : G) :
    ((orientPair d e).1=v ∨ (orientPair d e).2=v) ↔ (e.1=v ∨ e.2=v) := by
  unfold orientPair
  split
  · rfl
  · simp [or_comm]

theorem orientPair_difference [Fintype G] (d : G) (e : Edge G)
    (h : s(e.1,e.2)∈edgeOrbit d) :
    (orientPair d e).2=(orientPair d e).1+d := by
  have he := (edgeOrbit_mem_iff d e.1 e.2).mp h
  unfold orientPair
  split
  · rename_i h'
    exact (sub_eq_iff_eq_add.mp h').trans (add_comm d e.1)
  · rename_i h'
    have hr := he.resolve_left h'
    exact (sub_eq_iff_eq_add.mp hr).trans (add_comm d e.2)

def pairForSide {V : Type*} {k : ℕ} (f : Fin (2*k) → V) (b : Bool) (i : Fin k) :
    Edge V := if b then (f (oddPos i),f (nextEvenPos i)) else (f (evenPos i),f (oddPos i))

theorem pairForSide_list {V : Type*} {k : ℕ} (f : Fin (2*k) → V) (b : Bool) :
    List.ofFn (pairForSide f b) = if b then rightEdges f else leftEdges f := by
  cases b <;> rfl

def orientedKey (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) : List (Edge (ZMod (4*k+1))) :=
  List.ofFn (fun i => orientPair (slotDiff k order sw b i) (pairForSide f b i))

def keyStart (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (i : Fin k) : ZMod (4*k+1) :=
  (orientPair (slotDiff k order sw b i) (pairForSide f b i)).1

/-- The reoriented key list has exactly the same incidences as the actual
alternating matching, independent of the choice of orientation. -/
theorem orientedKey_degree (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : ZMod (4*k+1)) : deg (orientedKey k order sw f b) v =
      if v∈range f then 1 else 0 := by
  classical
  have h : deg (orientedKey k order sw f b) v=deg (List.ofFn (pairForSide f b)) v := by
    unfold deg orientedKey
    simp only [List.ofFn_eq_map,List.countP_map]
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply,decide_eq_true_eq]
    exact orientPair_incidence _ _ _
  rw [h,pairForSide_list]
  cases b
  · exact leftEdges_degree f hf v
  · exact rightEdges_degree f hf v

theorem orientedKey_cycle_rep (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order sw b i)) :
    orientedKey k order sw f b =
      List.ofFn (fun i => (keyStart k order sw f b i,
        keyStart k order sw f b i+slotDiff k order sw b i)) := by
  unfold orientedKey keyStart
  apply congrArg List.ofFn
  funext i
  exact Prod.ext rfl (orientPair_difference _ _ (h i))

theorem a_key_canonical_reps (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 3 ≤ (k:ℤ)) (hr : 4*r=3*((k:ℤ)+1)) (hW : WideA k r sw) (hsp : sw r=false)
    (b : Bool) :
    let f := zLabel k (aLabel k r sw)
    orientedKey k (aPairIndex k r) sw f b =
      List.ofFn (fun i => (keyStart k (aPairIndex k r) sw f b i,
        keyStart k (aPairIndex k r) sw f b i+slotDiff k (aPairIndex k r) sw b i)) := by
  apply orientedKey_cycle_rep
  intro i
  have h := a_key_slot_orbit k r sw hk hr hW hsp b i
  cases b <;> exact h

theorem b_key_canonical_reps (k : ℕ) (r : ℤ) (sw : ℤ → Bool)
    (hk : 5 ≤ (k:ℤ)) (hr : 4*r=3*(k:ℤ)+1) (hW : WideB k r sw)
    (hsp1 : sw 1=false) (hsp : sw r=false) (b : Bool) :
    let f := zLabel k (bLabel k r sw)
    orientedKey k (bPairIndex k r) sw f b =
      List.ofFn (fun i => (keyStart k (bPairIndex k r) sw f b i,
        keyStart k (bPairIndex k r) sw f b i+slotDiff k (bPairIndex k r) sw b i)) := by
  apply orientedKey_cycle_rep
  intro i
  have h := b_key_slot_orbit k r sw hk hr hW hsp1 hsp b i
  cases b <;> exact h

#print axioms orientPair_incidence
#print axioms orientPair_difference
#print axioms orientedKey_degree
#print axioms orientedKey_cycle_rep
#print axioms a_key_canonical_reps
#print axioms b_key_canonical_reps
end OddEPG
