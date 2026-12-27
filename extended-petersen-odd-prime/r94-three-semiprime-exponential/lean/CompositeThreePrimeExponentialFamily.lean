/- SPDX-License-Identifier: MIT -/
import CompositeThreeSignedPartner
import CompositeThreePrimeSafeIndices
import CompositeMatchingSafeOdd
import CompositeSignedSemiprimeExponentialFamily

namespace CompositeThreePrimeExponentialFamily
open Finset EPGHole EPGOrbit EPGGraph EPGGeneral OddEPG
open CompositeThreeSignedPartner CompositeThreePrimeSafeIndices CompositeMatchingSafeEven
open CompositeMatchingSafeOdd CompositeSafeSwapCount CompositeOddPowerSwapCount

theorem three_signed_even_family (h q : ℕ) (hh : 1≤h)
    (hn : 4*(2*h)+1=3*q) (hq : q.Prime) (hq200 : 200≤q) :
    ∃ F : Finset (Finset (ZMod (4*(2*h)+1))),
      2^(q/40)≤F.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*(2*h)+1) := by
  let U := threeSafeRanks q
  have hU : ∀ a∈U, h<a ∧ a≤2*h ∧ 4*h+1≤3*a ∧
      ¬MatchingProtected (2*h) (threeSignedPartner (2*h) q) (2*a-1) ∧
      ¬MatchingProtected (2*h) (threeSignedPartner (2*h) q) (2*a) := by
    intro a ha
    obtain ⟨ha1,ha2,ha3,hmod,hlo,hhi⟩ :=
      threeSafeRanks_even q h a hq200 (by omega) ha
    exact ⟨ha1,ha2,ha3,three_signed_middle_unprotected (2*h) q a hn hq (by omega) hmod hlo (by omega)⟩
  refine ⟨safeFamily h U,?_,?_⟩
  · rw [safeFamily_card h U hh (fun a ha=>⟨by have := (hU a ha).1; omega,(hU a ha).2.1⟩)]
    change 2^(q/40)≤2^(threeSafeRanks q).card
    rw [threeSafeRanks_card]
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    have hm := three_signed_parity_matching (2*h) q hn hq (by omega)
    apply matching_safe_even_from_indices h (threeSignedPartner (2*h) q) (subsetSwitch T) hh hm
    intro a ha
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
    exact ⟨ht.1,hU _ (htU ht.2)⟩

theorem three_signed_odd_family (k q : ℕ) (hk : 3≤k) (hkodd : k%2=1)
    (hn : 4*k+1=3*q) (hq : q.Prime) (hq200 : 200≤q) :
    ∃ F : Finset (Finset (ZMod (4*k+1))),
      2^(q/40)≤F.card ∧
      ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let U := threeSafeRanks q
  have hU : ∀ a∈U, 1≤a ∧ a≤k ∧ oddAllowed k (a:ℤ) ∧
      ¬MatchingProtected k (threeSignedPartner k q) (2*a-1) ∧
      ¬MatchingProtected k (threeSignedPartner k q) (2*a) := by
    intro a ha
    obtain ⟨ha1,ha2,ha3,hmod,hlo,hhi⟩ :=
      threeSafeRanks_odd q k a hq200 hn hkodd ha
    exact ⟨ha1,ha2,ha3,three_signed_middle_unprotected k q a hn hq (by omega) hmod hlo hhi⟩
  refine ⟨oddSafeFamily k U,?_,?_⟩
  · rw [oddSafeFamily_card k U (fun a ha=>⟨(hU a ha).1,(hU a ha).2.1⟩)]
    change 2^(q/40)≤2^(threeSafeRanks q).card
    rw [threeSafeRanks_card]
  · intro R hR
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
    have htU : T⊆U := mem_powerset.mp hT
    have hm := three_signed_parity_matching k q hn hq (by omega)
    apply matching_safe_odd_from_indices k hk hkodd (threeSignedPartner k q) hm (subsetSwitch T)
    intro a ha
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true ha
    have hcast : (a.toNat:ℤ)=a := by omega
    obtain ⟨ha1,ha2,had,hop,hep⟩ := hU _ (htU ht.2)
    refine ⟨by rwa [hcast] at had,?_,?_⟩
    · have he : (2*a-1).toNat=2*a.toNat-1 := by omega
      rwa [he]
    · have he : (2*a).toNat=2*a.toNat := by omega
      rwa [he]

/-- For every sufficiently large prime q≡3 mod4, the modulus 3q has at
least 2^floor(q/40) distinct literal folded connection sets giving
class-1 extended Petersen graphs. The rank reserve is explicit and
the proof has no external Hamilton decomposition hypothesis. -/
theorem three_signed_exponential_family (q : ℕ) (hq : q.Prime) (hq200 : 200≤q)
    (hmod : (3*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=3*q ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^(q/40)≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  let k := 3*q/4
  have hdiv := Nat.mod_add_div (3*q) 4
  have hn : 4*k+1=3*q := by dsimp [k]; omega
  have hk : 2≤k := by omega
  by_cases ho : k%2=1
  · obtain ⟨F,hc,hF⟩ := three_signed_odd_family k q (by omega) ho hn hq hq200
    exact ⟨k,hk,hn,F,hc,hF⟩
  · let h := k/2
    have he : k=2*h := by dsimp [h]; omega
    have hh : 1≤h := by omega
    have hn' : 4*(2*h)+1=3*q := by omega
    obtain ⟨F,hc,hF⟩ := three_signed_even_family h q hh hn' hq hq200
    exact ⟨2*h,by omega,hn',F,hc,hF⟩

/-- The earlier ratio-independent semiprime exponential bound now
includes the missing smaller prime 3. -/
theorem all_semiprime_uniform_exponential_family (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3≤p) (hpq : p<q)
    (hq200 : 200≤q) (hmod : (p*q)%4=1) :
    ∃ k : ℕ, 2≤k ∧ 4*k+1=p*q ∧
      ∃ F : Finset (Finset (ZMod (4*k+1))),
        2^((p*q)/2000)≤F.card ∧
        ∀ R∈F, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  by_cases hp5 : 5≤p
  · exact CompositeSignedSemiprimeExponentialFamily.signed_semiprime_uniform_exponential_family p q hp hq hp5 hpq hq200 hmod
  · have he : p=3 := by
      interval_cases p
      · rfl
      · exact False.elim ((by decide : ¬Nat.Prime 4) hp)
    subst p
    obtain ⟨k,hk,hn,F,hc,hF⟩ := three_signed_exponential_family q hq hq200 hmod
    exact ⟨k,hk,hn,F,(Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3*q/2000≤q/40)).trans hc,hF⟩

#print axioms three_signed_even_family
#print axioms three_signed_odd_family
#print axioms three_signed_exponential_family
#print axioms all_semiprime_uniform_exponential_family
end CompositeThreePrimeExponentialFamily
