/- SPDX-License-Identifier: MIT -/
import OddEPGHoleCore
import PrimeCyclePath
set_option warningAsError true
namespace OddEPG
open Set EPGHole EPGOrbit
theorem keyHoleMap_endpoint_raw (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    (keyHoleMap k order sw f b p).val =
      if p.2 then (orientPair (slotDiff k order sw b p.1) (pairForSide f b p.1)).2
      else (orientPair (slotDiff k order sw b p.1) (pairForSide f b p.1)).1 := by
  rcases p with ⟨i,t⟩
  by_cases h : (pairForSide f b i).2-(pairForSide f b i).1=slotDiff k order sw b i
  · have hf : flipForSlot k order sw f b i=false := by simp [flipForSlot,h]
    unfold keyHoleMap orientedSidePos swapBit orientPair
    simp only [Function.comp_apply,hf,Bool.false_eq_true,if_false,if_pos h]
    cases b <;> cases t <;> rfl
  · have hf : flipForSlot k order sw f b i=true := by simp [flipForSlot,h]
    unfold keyHoleMap orientedSidePos swapBit orientPair
    simp only [Function.comp_apply,hf,if_true,if_neg h]
    cases b <;> cases t <;> rfl

theorem holeEquiv_endpoint (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order sw b i))
    (p : Fin k × Bool) :
    ((holeEquiv k order sw f hf b) p).val =
      if p.2 then keyStart k order sw f b p.1+slotDiff k order sw b p.1
      else keyStart k order sw f b p.1 := by
  change (keyHoleMap k order sw f b p).val = _
  rw [keyHoleMap_endpoint_raw]
  unfold keyStart
  rw [orientPair_difference _ _ (h p.1)]

/-- A designated positive length is never zero, so each orbit is a spanning
prime cycle. -/
theorem slotDiff_nonzero {k : ℕ} {order : ℤ → ℤ} (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ))) (b : Bool) (i : Fin k) :
    slotDiff k order sw b i ≠ 0 := by
  have h := slotDiff_mem sw ord b i
  have hn : NeZero (4*k+1) := ⟨by omega⟩
  intro hz
  rw [hz] at h
  exact (positiveLengths_noOpposite _ h) (by simpa using h)

variable (k : ℕ) [Fact (4*k+1).Prime]

def nearAtSlot (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (b : Bool) (p : Fin k × Bool) :
    List (Edge (ZMod (4*k+1))) :=
  let u := keyStart k order sw f b p.1
  let d := slotDiff k order sw b p.1
  if p.2 then pairedEdges (primePath u d).tail else pairedEdges (primePath u d)

theorem nearAtSlot_near (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order sw b i))
    (p : Fin k × Bool) :
    Near (nearAtSlot k order sw f b p) (((holeEquiv k order sw f hf b) p).val) := by
  rw [holeEquiv_endpoint k order sw f hf b h]
  unfold nearAtSlot
  have hp := prime_cycle_near_split (keyStart k order sw f b p.1)
    (slotDiff k order sw b p.1) (slotDiff_nonzero sw ord b p.1) (by omega : (4*k)%2=0)
  rcases p with ⟨i,t⟩
  cases t
  · exact hp.1
  · exact hp.2.1

noncomputable def nearAtHole (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : { v : ZMod (4*k+1) // v∈range f }) : List (Edge (ZMod (4*k+1))) :=
  nearAtSlot k order sw f b ((holeEquiv k order sw f hf b).symm v)

theorem nearAtHole_near (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (h : ∀ i : Fin k, s((pairForSide f b i).1,(pairForSide f b i).2)∈
      edgeOrbit (slotDiff k order sw b i))
    (v : { v : ZMod (4*k+1) // v∈range f }) :
    Near (nearAtHole k order sw f hf b v) v.val := by
  unfold nearAtHole
  have hn := nearAtSlot_near k order sw ord f hf b h ((holeEquiv k order sw f hf b).symm v)
  simpa only [Equiv.apply_symm_apply] using hn

#print axioms holeEquiv_endpoint
#print axioms slotDiff_nonzero
#print axioms nearAtSlot_near
#print axioms nearAtHole_near
end OddEPG
