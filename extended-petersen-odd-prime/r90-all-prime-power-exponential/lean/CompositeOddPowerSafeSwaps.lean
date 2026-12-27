/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerEPG
import CompositePowerSafeSwaps

namespace CompositeOddPowerSafeSwaps
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral Finset
open CompositePowerPartner CompositePowerSafeSwaps CompositePrimePowerEPG CompositeOddPowerEPG
open MatchedRainbowEPG
abbrev V (k : ℕ) := ZMod (4*k+1)

def OddPowerSafeSwaps (k p B : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool) : Prop :=
  ∀ i : Fin k, sw (order (slot i))=true →
    ∀ b : Bool, ¬p∣(slotDiff k order (fun _=>false) b i).val ∧
      B<(slotDiff k order (fun _=>false) b i).val

theorem odd_slot_switch (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (b : Bool) (i : Fin k) :
    slotDiff k order sw b i =
      slotDiff k order (fun _=>false) (if sw (order (slot i)) then !b else b) i := by
  cases b <;> cases hs : sw (order (slot i)) <;>
    simp [slotDiff,lrLength,leftLength,rightLength,hs]

theorem odd_power_signed_closed (k p e : ℕ) (hn : 4*k+1=p^e)
    (hp : p.Prime) (hp3 : 3≤p)
    (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : OddPowerSafeSwaps k p (p^(e-1)) order sw) :
    ∀ b i, ¬(4*k+1).Coprime (slotDiff k order sw b i).val →
      ∃ j, (slotDiff k order sw b j).val=powerPartner p e (slotDiff k order sw b i).val := by
  intro b i hnu
  let a := (slotDiff k order sw b i).val
  change ¬(4*k+1).Coprime a at hnu
  have ha : a∈Finset.Icc 1 (2*k) := by
    have hv := (mem_positiveLengths_iff _).mp (slotDiff_mem sw ord b i)
    change 0<a ∧ 2*a<4*k+1 at hv
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he : 0<e := by
    by_contra! he
    have hz : e=0 := by omega
    rw [hz,pow_zero] at hn
    have : a≠0 := by have := Finset.mem_Icc.mp ha; omega
    have : k=0 := by omega
    rw [this] at ha
    have := Finset.mem_Icc.mp ha
    omega
  have hnu' : ¬p.Coprime a := by
    rw [hn,Nat.coprime_pow_left_iff he] at hnu
    exact hnu
  have hdiv := hp.dvd_iff_not_coprime.mpr hnu'
  have hsi : sw (order (slot i))=false := by
    cases he : sw (order (slot i))
    · rfl
    · have heq := odd_slot_switch k order sw b i
      simp [he] at heq
      change p∣(slotDiff k order sw b i).val at hdiv
      rw [heq] at hdiv
      exact False.elim ((hs i he (!b)).1 hdiv)
  have hei := odd_slot_switch k order sw b i
  simp [hsi] at hei
  have hqbound := powerPartner_below k p e a hn hp hp3 ha hnu
  have hnuDefault : ¬(4*k+1).Coprime (slotDiff k order (fun _=>false) b i).val := by
    change ¬(4*k+1).Coprime (slotDiff k order sw b i).val at hnu
    rwa [hei] at hnu
  obtain ⟨j,hj⟩ := order_default_partner_closed k p e hn hp hp3 order ord b i hnuDefault
  rw [←hei] at hj
  have hsj : sw (order (slot j))=false := by
    cases he : sw (order (slot j))
    · rfl
    · have hlarge := (hs j he b).2
      rw [hj] at hlarge
      change p^(e-1)<powerPartner p e a at hlarge
      omega
  have hej := odd_slot_switch k order sw b j
  simp [hsj] at hej
  exact ⟨j,by rw [hej]; exact hj⟩

theorem power_signed_order_chromaticIndex (k p e : ℕ) (hk : 0<k)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : OddPowerSafeSwaps k p (p^(e-1)) order sw)
    (f : Fin (2*k) → V k) (hf : Function.Injective f)
    (hkey : ∀ b i, s((pairForSide f b i).1,(pairForSide f b i).2) ∈
      edgeOrbit (slotDiff k order sw b i)) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (slotDiff k order sw false))) (2*k+1) := by
  classical
  refine matched_rainbow_chromaticIndex k hk (powerPartner p e)
    (slotDiff k order sw) (odd_power_signed_closed k p e hn hp hp3 order sw ord hs) ?_ ?_ ?_
    (slotDiff_inj sw ord) (slotDiff_mem sw ord) (slotDiff_surj sw ord) f hf hkey
  · intro a ha hnu
    exact (powerPartner_spec k p e a hn hp hp3 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact powerPartner_injOn k p e hn hp hp3 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    exact power_partner_pair k p e a hn hp hp3 ha hnu

/-- A switch bit restricted to a literal pair index, independent of the
auxiliary ordering of the key. -/
def OddSafeIndex (k p B : ℕ) (a : ℤ) : Prop :=
  oddAllowed k a ∧ ¬p∣(2*a-1).toNat ∧ ¬p∣(2*a).toNat ∧ B<(2*a-1).toNat

theorem odd_order_safe_from_indices (k p B : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)))
    (hs : ∀ a, sw a=true → OddSafeIndex k p B a) :
    OddPowerSafeSwaps k p B order sw := by
  intro i hi b
  let a := order (slot i)
  have ha := ord.mapsTo (slot_mem i)
  change a∈Set.Icc 1 (k:ℤ) at ha
  change sw a=true at hi
  obtain ⟨_,hOdd,hEven,hLarge⟩ := hs a hi
  have hv (c : Bool) : ((slotDiff k order (fun _=>false) c i).val:ℤ)=
      lrLength (fun _=>false) c a := by
    obtain ⟨hl0,hl1⟩ := lrLength_bounds (fun _=>false) c ha
    unfold slotDiff
    change (((lrLength (fun _=>false) c a : V k)).val:ℤ)=_
    rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
    push_cast
    omega
  have hvo : ((slotDiff k order (fun _=>false) false i).val:ℤ)=2*a-1 := by
    simpa [lrLength,leftLength] using hv false
  have hve : ((slotDiff k order (fun _=>false) true i).val:ℤ)=2*a := by
    simpa [lrLength,rightLength] using hv true
  have hvo' : (slotDiff k order (fun _=>false) false i).val=(2*a-1).toNat := by omega
  have hve' : (slotDiff k order (fun _=>false) true i).val=(2*a).toNat := by omega
  cases b
  · rw [hvo']
    exact ⟨hOdd,hLarge⟩
  · rw [hve']
    exact ⟨hEven,by omega⟩

theorem odd_power_safe_prescribed_chromaticIndex (k p e : ℕ) (hk : 3≤k)
    (hodd : k%2=1) (hn : 4*k+1=p^e)
    (hp : p.Prime) (hp3 : 3≤p) (sw : ℤ → Bool)
    (hs : ∀ a, sw a=true → OddSafeIndex k p (p^(e-1)) a) :
    HasChromaticIndex (extendedPetersen (prescribedLengths k sw)) (2*k+1) := by
  by_cases h3 : k%4=3
  · let r : ℤ := 3*((k:ℤ)+1)/4
    have hm : (k:ℤ)%4=3 := by exact_mod_cast h3
    have hr : 4*r=3*((k:ℤ)+1) := by dsimp [r]; omega
    have hk' : 3 ≤ (k:ℤ) := by exact_mod_cast hk
    have hA : ∀ i, sw i=true → aAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_pos h3,r] using (hs i hi).1
    obtain ⟨hW,hsp⟩ := aAllowed_wide k r sw hA
    rw [←sideDiffs_eq_prescribed sw (aPairIndex_bij hk' hr)]
    apply power_signed_order_chromaticIndex k p e (by omega) hn hp hp3
      (aPairIndex k r) sw (aPairIndex_bij hk' hr)
      (odd_order_safe_from_indices k p (p^(e-1)) _ sw (aPairIndex_bij hk' hr) hs)
      (zLabel k (aLabel k r sw)) (aZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := a_key_slot_orbit k r sw hk' hr hW hsp b i
    cases b <;> exact h
  · have h1 : k%4=1 := by omega
    let r : ℤ := (3*(k:ℤ)+1)/4
    have hm : (k:ℤ)%4=1 := by exact_mod_cast h1
    have hr : 4*r=3*(k:ℤ)+1 := by dsimp [r]; omega
    have hk' : 5 ≤ (k:ℤ) := by omega
    have hB : ∀ i, sw i=true → bAllowed k r i := by
      intro i hi
      simpa only [oddAllowed,if_neg h3,r] using (hs i hi).1
    obtain ⟨hW,h1',hr'⟩ := bAllowed_wide k r sw hB
    rw [←sideDiffs_eq_prescribed sw (bPairIndex_bij hk' hr)]
    apply power_signed_order_chromaticIndex k p e (by omega) hn hp hp3
      (bPairIndex k r) sw (bPairIndex_bij hk' hr)
      (odd_order_safe_from_indices k p (p^(e-1)) _ sw (bPairIndex_bij hk' hr) hs)
      (zLabel k (bLabel k r sw)) (bZLabel_injective k r sw hk' hr hW)
    intro b i
    have h := b_key_slot_orbit k r sw hk' hr hW h1' hr' b i
    cases b <;> exact h

#print axioms odd_slot_switch
#print axioms odd_power_signed_closed
#print axioms power_signed_order_chromaticIndex
#print axioms odd_order_safe_from_indices
#print axioms odd_power_safe_prescribed_chromaticIndex
end CompositeOddPowerSafeSwaps
