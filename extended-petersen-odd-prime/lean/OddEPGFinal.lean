/- SPDX-License-Identifier: MIT -/
import PrimeSlotsFactors
import OddEPGHoleEnumeration
import NearCycleAggregate
set_option warningAsError true
namespace OddEPG
open Set EPGHole EPGOrbit EPGGraph
variable (k : ℕ) [Fact (4*k+1).Prime]

noncomputable def nearOnLabel (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool)
    (v : ZMod (4*k+1)) : List (Edge (ZMod (4*k+1))) := by
  classical
  exact if hv : v∈range f then nearAtHole k order sw f hf b ⟨v,hv⟩ else []

theorem nearOnLabel_flatMap (order : ℤ → ℤ) (sw : ℤ → Bool)
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f) (b : Bool) :
    (List.ofFn f).flatMap (nearOnLabel k order sw f hf b) =
      (supportNearList k order sw f hf b).flatten := by
  classical
  rw [List.flatMap_def,List.map_ofFn]
  unfold supportNearList
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext q
  have hq : f q ∈ range f := ⟨q,rfl⟩
  change nearOnLabel k order sw f hf b (f q) = nearAtHole k order sw f hf b (supportAt f q)
  simp [nearOnLabel,hq,supportAt]

/-- Actual prime-order extended Petersen factorization whenever the
prescribed alternating rainbow key has the required distinct labels. -/
theorem rainbow_key_factors (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Icc 1 (k:ℤ)) (Icc 1 (k:ℤ)))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (h : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order sw b i)) :
    HasFactors (extendedPetersen (sideDiffs k order sw false)) (2*k+1) := by
  classical
  let H := List.ofFn f
  let u := keyStart k order sw f
  let d := slotDiff k order sw
  let K := orientedKey k order sw f
  let N := nearOnLabel k order sw f hf
  change HasFactors (extendedPetersen (slotLengthSet (d false))) (2*k+1)
  apply prime_slots_factors (m:=4*k) u d K N H
    (List.nodup_ofFn.mpr hf) (by simp [H])
  · intro b i j he
    have h' := (slotDiff_inj sw ord) (a₁:=(b,i)) (a₂:=(b,j)) he
    exact congrArg Prod.snd h'
  · intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact OddEPG.slotDiff_mem sw ord false i
  · have ⟨hd,hu⟩ := sideDiffs_partition sw ord
    change sideDiffs k order sw true = positiveLengths (4*k+1) \ sideDiffs k order sw false
    ext x
    rw [Finset.mem_sdiff,←hu,Finset.mem_union]
    constructor
    · intro hR
      exact ⟨Or.inr hR,fun hL => Finset.disjoint_left.mp hd hL hR⟩
    · rintro ⟨hL|hR,hn⟩
      · exact (hn hL).elim
      · exact hR
  · intro b v
    change deg (orientedKey k order sw f b) v = if v ∈ List.ofFn f then 1 else 0
    simpa only [List.mem_ofFn,Set.mem_range] using orientedKey_degree k order sw f hf b v
  · intro b v hv
    have hv' : v∈range f := List.mem_ofFn.mp hv
    change Near (nearOnLabel k order sw f hf b v) v
    simpa [nearOnLabel,hv'] using nearAtHole_near k order sw ord f hf b (h b) ⟨v,hv'⟩
  · intro b
    have hNear := support_near_flatten_perm k order sw f hf b
    rw [←nearOnLabel_flatMap k order sw f hf b] at hNear
    have hPerm : (H.flatMap (N b)).Perm
        ((List.finRange k).flatMap (fun i=>cycleFirst (u b i) (d b i) ++ cycleSecond (u b i) (d b i))) := by
      simpa [H,N,nearAtSlot,u,d,cycleFirst,cycleSecond] using hNear
    have hCycle := (primeKeyNear_cover (List.finRange k) (u b) (d b)
      (H.flatMap (N b)) hPerm
      (fun i _ => OddEPG.slotDiff_nonzero sw ord b i) (by omega : (4*k)%2=0)).1
    change (K b ++ H.flatMap (N b)).Perm (slotCycles (u b) (d b))
    rw [show K b = List.ofFn (fun i => (u b i,u b i+d b i)) from
      orientedKey_cycle_rep k order sw f b (h b),List.ofFn_eq_map]
    exact hCycle

theorem caseA_actual_factors (r : ℤ) (sw : ℤ → Bool)
    (hk : 3 ≤ (k:ℤ)) (hr : 4*r=3*((k:ℤ)+1)) (hW : WideA k r sw)
    (hsp : sw r=false) :
    HasFactors (extendedPetersen (sideDiffs k (aPairIndex k r) sw false)) (2*k+1) := by
  apply rainbow_key_factors k (aPairIndex k r) sw (aPairIndex_bij hk hr)
    (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk hr hW)
  intro b i
  have h := a_key_slot_orbit k r sw hk hr hW hsp b i
  cases b <;> exact h

theorem caseB_actual_factors (r : ℤ) (sw : ℤ → Bool)
    (hk : 5 ≤ (k:ℤ)) (hr : 4*r=3*(k:ℤ)+1) (hW : WideB k r sw)
    (hsp1 : sw 1=false) (hsp : sw r=false) :
    HasFactors (extendedPetersen (sideDiffs k (bPairIndex k r) sw false)) (2*k+1) := by
  apply rainbow_key_factors k (bPairIndex k r) sw (bPairIndex_bij hk hr)
    (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk hr hW)
  intro b i
  have h := b_key_slot_orbit k r sw hk hr hW hsp1 hsp b i
  cases b <;> exact h

#print axioms nearOnLabel_flatMap
#print axioms rainbow_key_factors
#print axioms caseA_actual_factors
#print axioms caseB_actual_factors
end OddEPG
