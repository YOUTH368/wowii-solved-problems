/- SPDX-License-Identifier: MIT -/
import CompositePrimePowerEPG

namespace CompositeOddPowerEPG
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral
open CompositePrimePowerEPG CompositePrimeSquareEPG CompositePowerPartner MatchedRainbowEPG
open Finset

/-- For any pair-index permutation, the unswapped odd-key slots have
literal parity exactly as the default even-key slots. -/
theorem order_default_parity (k : ℕ) (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (b : Bool) (i : Fin k) :
    (slotDiff k order (fun _=>false) b i).val%2=if b then 0 else 1 := by
  obtain ⟨hlen0,hlen1⟩ := lrLength_bounds (fun _=>false) b (ord.mapsTo (slot_mem i))
  have hv : ((slotDiff k order (fun _=>false) b i).val:ℤ)=
      lrLength (fun _=>false) b (order (slot i)) := by
    unfold slotDiff
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
    push_cast
    omega
  have hpar : ((slotDiff k order (fun _=>false) b i).val:ℤ)%2=if b then 0 else 1 := by
    rw [hv]
    cases b <;> simp [lrLength,leftLength,rightLength]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hpar ⊢ <;> exact_mod_cast hpar

theorem order_default_partner_closed (k p e : ℕ)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ))) :
    ∀ b i, ¬(4*k+1).Coprime (slotDiff k order (fun _=>false) b i).val →
      ∃ j, (slotDiff k order (fun _=>false) b j).val=
        powerPartner p e (slotDiff k order (fun _=>false) b i).val := by
  intro b i hnu
  let a := (slotDiff k order (fun _=>false) b i).val
  have ha : a∈Finset.Icc 1 (2*k) := by
    have hpos := (mem_positiveLengths_iff _).mp (slotDiff_mem (fun _=>false) ord b i)
    change 0<a ∧ 2*a<4*k+1 at hpos
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let q := powerPartner p e a
  obtain ⟨hq,_,hpar,_⟩ := powerPartner_spec k p e a hn hp hp3 ha hnu
  have hq' : q∈Finset.Icc 1 (2*k) := hq
  have hqb := Finset.mem_Icc.mp hq'
  have hcast : (q:ZMod (4*k+1))∈positiveLengths (4*k+1) := by
    apply (mem_positiveLengths_iff _).mpr
    rw [ZMod.val_natCast_of_lt (by omega)]
    constructor <;> omega
  obtain ⟨c,j,hj⟩ := slotDiff_surj (fun _=>false) ord _ hcast
  have hjv : (slotDiff k order (fun _=>false) c j).val=q := by
    rw [hj,ZMod.val_natCast_of_lt (by omega)]
  have hbpar := order_default_parity k order ord b i
  have hcpar := order_default_parity k order ord c j
  change q%2=a%2 at hpar
  change a%2=(if b then 0 else 1) at hbpar
  rw [hjv,hpar,hbpar] at hcpar
  have hbc : c=b := by cases b <;> cases c <;> simp_all
  subst c
  exact ⟨j,hjv⟩

theorem order_default_odd_lengths (k : ℕ) (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ))) :
    slotLengthSet (slotDiff k order (fun _=>false) false) =
      (positiveLengths (4*k+1)).filter (fun a => a.val%2=1) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨slotDiff_mem (fun _=>false) ord false i,
      by simpa using order_default_parity k order ord false i⟩
  · intro ha
    obtain ⟨ha,hpar⟩ := mem_filter.mp ha
    obtain ⟨b,i,rfl⟩ := slotDiff_surj (fun _=>false) ord a ha
    cases b
    · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · have hb := order_default_parity k order ord true i
      simp at hb
      omega

theorem power_order_chromaticIndex (k p e : ℕ) (hk : 0<k)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (order : ℤ → ℤ)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (f : Fin (2*k) → ZMod (4*k+1)) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order (fun _=>false) b i)) :
    HasChromaticIndex
      (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1))) (2*k+1) := by
  classical
  rw [←order_default_odd_lengths k order ord]
  refine matched_rainbow_chromaticIndex k hk (powerPartner p e)
    (slotDiff k order (fun _=>false))
    (order_default_partner_closed k p e hn hp hp3 order ord) ?_ ?_ ?_
    (slotDiff_inj (fun _=>false) ord) (slotDiff_mem (fun _=>false) ord)
    (slotDiff_surj (fun _=>false) ord) f hf hkey
  · intro a ha hnu
    exact (powerPartner_spec k p e a hn hp hp3 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact powerPartner_injOn k p e hn hp hp3 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    exact power_partner_pair k p e a hn hp hp3 ha hnu

theorem odd_power_default_chromaticIndex (k p e : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p) :
    HasChromaticIndex
      (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1))) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, (fun _ : ℤ => false) i=true → aAllowed k r i := by simp
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r (fun _=>false) hA
    apply power_order_chromaticIndex k p e (by omega) hn hp hp3
      (aPairIndex k r) (aPairIndex_bij hk' hr)
      (zLabel k (aLabel k r (fun _=>false)))
      (aZLabel_injective k r (fun _=>false) hk' hr hW)
    intro b i
    have hh := a_key_slot_orbit k r (fun _=>false) hk' hr hW hsp b i
    cases b <;> exact hh
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, (fun _ : ℤ => false) i=true → bAllowed k r i := by simp
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r (fun _=>false) hB
    apply power_order_chromaticIndex k p e (by omega) hn hp hp3
      (bPairIndex k r) (bPairIndex_bij hk' hr)
      (zLabel k (bLabel k r (fun _=>false)))
      (bZLabel_injective k r (fun _=>false) hk' hr hW)
    intro b i
    have hh := b_key_slot_orbit k r (fun _=>false) hk' hr hW h1' hr' b i
    cases b <;> exact hh

/-- Complete odd/even-default prime-power family at modulus 4k+1,
excluding the k=1 Petersen exception. -/
theorem all_power_odd_partition_chromaticIndex (k p e : ℕ) (hk : 2≤k)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p) :
    HasChromaticIndex
      (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1))) (2*k+1) := by
  by_cases ho : k%2=1
  · exact odd_power_default_chromaticIndex k p e (by omega) ho hn hp hp3
  · have he : k=2*(k/2) := by omega
    let h := k/2
    have hh : 1≤h := by dsimp [h]; omega
    have hn' : 4*(2*h)+1=p^e := by dsimp [h]; omega
    have hc := power_default_chromaticIndex h p e hh hn' hp hp3
    rw [square_default_odd_lengths h hh] at hc
    rw [he]
    exact hc

theorem power_mod_four_odd_partition_chromaticIndex (p e : ℕ) (hp : p.Prime)
    (hp3 : 3≤p) (hmod : p^e%4=1) (h9 : 9≤p^e) :
    ∃ k : ℕ,2≤k ∧ 4*k+1=p^e ∧
      HasChromaticIndex
        (extendedPetersen ((positiveLengths (4*k+1)).filter (fun a => a.val%2=1)))
        (2*k+1) := by
  let k := p^e/4
  have hm := Nat.mod_add_div (p^e) 4
  have hk : 2≤k := by dsimp [k]; omega
  have hn : 4*k+1=p^e := by dsimp [k]; omega
  exact ⟨k,hk,hn,all_power_odd_partition_chromaticIndex k p e hk hn hp hp3⟩

#print axioms order_default_parity
#print axioms order_default_partner_closed
#print axioms order_default_odd_lengths
#print axioms power_order_chromaticIndex
#print axioms odd_power_default_chromaticIndex
#print axioms all_power_odd_partition_chromaticIndex
#print axioms power_mod_four_odd_partition_chromaticIndex
end CompositeOddPowerEPG
