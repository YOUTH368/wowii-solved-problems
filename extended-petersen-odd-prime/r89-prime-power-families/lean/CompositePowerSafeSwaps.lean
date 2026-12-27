/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerEPG
import CompositeSafeSwapCount

namespace CompositePowerSafeSwaps
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG Finset
open CompositeDefaultEvenKey CompositeSignedEvenKey CompositePowerPairBridge CompositePowerPartner
open CompositePrimePowerEPG CompositeSafeSwapCount MatchedRainbowEPG

def PowerSafeSwaps (h p B : ℕ) (sw : ℤ → Bool) : Prop :=
  ∀ i : Fin (2*h), sw (pairIndex h i.val)=true →
    ∀ b : Bool, ¬p∣(defaultEvenDiff h b i).val ∧ B<(defaultEvenDiff h b i).val

/-- Every prime-power matched unit partner lies below p^(e-1). -/
theorem powerPartner_below (k p e a : ℕ) (hn : 4*k+1=p^e) (hp : p.Prime)
    (hp3 : 3≤p) (ha : a∈Finset.Icc 1 (2*k)) (hnu : ¬(4*k+1).Coprime a) :
    powerPartner p e a < p^(e-1) := by
  have ha' := Finset.mem_Icc.mp ha
  have hapos : 0<a ∧ 2*a<p^e := by omega
  have hnu' : ¬(p^e).Coprime a := by rwa [hn] at hnu
  obtain ⟨_,_,_,_,_,_,_,hvlt,hbSum,_,_,_⟩ :=
    powerPartner_aux p e a hp hp3 hapos hnu'
  omega

theorem power_signed_closed (h p e : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hn : 4*(2*h)+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (hs : PowerSafeSwaps h p (p^(e-1)) sw) :
    ∀ b i, ¬(4*(2*h)+1).Coprime (signedEvenDiff h sw b i).val →
      ∃ j, (signedEvenDiff h sw b j).val=powerPartner p e (signedEvenDiff h sw b i).val := by
  intro b i hnu
  let a := (signedEvenDiff h sw b i).val
  change ¬(4*(2*h)+1).Coprime a at hnu
  have ha : a∈Finset.Icc 1 (2*(2*h)) := by
    have hv := (mem_positiveLengths_iff _).mp (signedEvenDiff_positive h sw hh b i)
    change 0<a ∧ 2*a<4*(2*h)+1 at hv
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he : 0<e := by
    by_contra! he
    have hz : e=0 := by omega
    rw [hz,pow_zero] at hn
    omega
  have hnu' : ¬p.Coprime a := by
    rw [hn,Nat.coprime_pow_left_iff he] at hnu
    exact hnu
  have hdiv := hp.dvd_iff_not_coprime.mpr hnu'
  have hsi : sw (pairIndex h i.val)=false := by
    cases he : sw (pairIndex h i.val)
    · rfl
    · have heq := signedEvenDiff_switch h sw b i
      simp [he] at heq
      change p∣(signedEvenDiff h sw b i).val at hdiv
      rw [heq] at hdiv
      exact False.elim ((hs i he (!b)).1 hdiv)
  have hei := signedEvenDiff_switch h sw b i
  simp [hsi] at hei
  have hqbound := powerPartner_below (2*h) p e a hn hp hp3 ha hnu
  obtain ⟨hq,_,hpar,_⟩ := powerPartner_spec (2*h) p e a hn hp hp3 ha hnu
  have haeq : a=(defaultEvenDiff h b i).val := congrArg ZMod.val hei
  have hpar' : (powerPartner p e a)%2=(defaultEvenDiff h b i).val%2 :=
    hpar.trans (congrArg (fun z : ℕ => z%2) haeq)
  obtain ⟨j,hj⟩ := defaultEven_same_parity_onto h hh b i _ hq hpar'
  have hsj : sw (pairIndex h j.val)=false := by
    cases he : sw (pairIndex h j.val)
    · rfl
    · have hlarge := (hs j he b).2
      rw [hj] at hlarge
      omega
  have hej := signedEvenDiff_switch h sw b j
  simp [hsj] at hej
  exact ⟨j,by rw [hej]; exact hj⟩

theorem power_safe_signed_chromaticIndex (h p e : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hn : 4*(2*h)+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (ha : admissible h sw) (hs : PowerSafeSwaps h p (p^(e-1)) sw) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  classical
  refine matched_rainbow_chromaticIndex (2*h) (by omega) (powerPartner p e)
    (signedEvenDiff h sw) (power_signed_closed h p e sw hh hn hp hp3 hs) ?_ ?_ ?_
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (signedEvenLabel_injective h sw hh ha) (signedEven_key h sw hh ha)
  · intro a ha hnu
    exact (powerPartner_spec (2*h) p e a hn hp hp3 ha hnu).2.1
  · intro a ha b hb hna hnb he
    exact powerPartner_injOn (2*h) p e hn hp hp3 ⟨ha,hna⟩ ⟨hb,hnb⟩ he
  · intro a ha hnu
    exact power_partner_pair (2*h) p e a hn hp hp3 ha hnu

def PowerSafeFirstBlock (h p B a : ℕ) : Prop :=
  h<a ∧ a≤2*h ∧ 4*h+1≤3*a ∧ ¬p∣(2*a-1) ∧ ¬p∣(2*a) ∧ B<2*a-1

theorem power_firstBlock_is_safe (h p B : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hs : ∀ a : ℤ, sw a=true → 0≤a ∧ PowerSafeFirstBlock h p B a.toNat) :
    admissible h sw ∧ PowerSafeSwaps h p B sw := by
  constructor
  · intro a ha
    obtain ⟨ha0,ha1,ha2,ha3,_,_,_⟩ := hs a ha
    left
    omega
  · intro i hi b
    let a := (pairIndex h i.val).toNat
    have hai : (a:ℤ)=pairIndex h i.val := by
      dsimp [a]
      have h0 := (hs _ hi).1
      omega
    obtain ⟨_,ha1,_,_,hdOdd,hdEven,hLarge⟩ := hs (pairIndex h i.val) hi
    change h<a at ha1
    change ¬p∣2*a-1 at hdOdd
    change ¬p∣2*a at hdEven
    change B<2*a-1 at hLarge
    have hi0 : (i.val:ℤ)<(h:ℤ) := by
      by_contra! hle
      rw [pairIndex,if_neg (by omega)] at hai
      omega
    have hOdd := defaultEvenDiff_val h hh false i
    have hEven := defaultEvenDiff_val h hh true i
    rw [slotInt,if_pos rfl,oddLen,←hai] at hOdd
    rw [slotInt,if_neg (by decide : true ≠ false),evenLen,evenIndex,if_pos hi0,←hai] at hEven
    have hOddN : (defaultEvenDiff h false i).val=2*a-1 := by omega
    have hEvenN : (defaultEvenDiff h true i).val=2*a := by omega
    cases b
    · rw [hOddN]
      exact ⟨hdOdd,hLarge⟩
    · rw [hEvenN]
      exact ⟨hdEven,by omega⟩

theorem power_safeFamily_chromaticIndex (h p e : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (U : Finset ℕ) (hU : ∀ a∈U, PowerSafeFirstBlock h p (p^(e-1)) a) :
    ∀ R∈safeFamily h U, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have htU : T⊆U := mem_powerset.mp hT
  have hs : ∀ a : ℤ, subsetSwitch T a=true → 0≤a ∧ PowerSafeFirstBlock h p (p^(e-1)) a.toNat := by
    intro a ha
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
    exact ⟨ht.1,hU _ (htU ht.2)⟩
  obtain ⟨had,hsa⟩ := power_firstBlock_is_safe h p (p^(e-1)) (subsetSwitch T) hh hs
  exact power_safe_signed_chromaticIndex h p e (subsetSwitch T) hh hn hp hp3 had hsa

#print axioms powerPartner_below
#print axioms power_signed_closed
#print axioms power_safe_signed_chromaticIndex
#print axioms power_firstBlock_is_safe
#print axioms power_safeFamily_chromaticIndex
end CompositePowerSafeSwaps
