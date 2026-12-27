/- SPDX-License-Identifier: MIT -/
import CompositePrimeSquareEPG

namespace CompositeSignedEvenKey
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG
open CompositeIntegerRainbow CompositeSignedFamilies Finset CompositeDefaultEvenKey

abbrev W (h : ℕ) := ZMod (4*(2*h)+1)

def signedEvenDiff (h : ℕ) (sw : ℤ → Bool) (b : Bool) (i : Fin (2*h)) : W h :=
  compositeIntSlotDiff (2*h) (slotInt h sw) b i

def signedEvenLabel (h : ℕ) (sw : ℤ → Bool) (q : Fin (2*(2*h))) : W h :=
  zLabel (2*h) (label h sw) q

theorem signedEvenDiff_injective (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) :
    Function.Injective (fun p : Bool × Fin (2*h) => signedEvenDiff h sw p.1 p.2) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  rintro ⟨b,i⟩ ⟨c,j⟩ hEq
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ)<2*(h:ℤ) := by exact_mod_cast j.isLt
  have h0i : 0≤(i.val:ℤ) := by positivity
  have h0j : 0≤(j.val:ℤ) := by positivity
  have hbi := slotInt_bounds sw b hhi h0i hi
  have hcj := slotInt_bounds sw c hhi h0j hj
  have he : slotInt (h:ℤ) sw b i.val =
      slotInt (h:ℤ) sw c j.val := by
    apply intLength_cast_inj (k:=2*h) (by exact ⟨hbi.1, by push_cast; omega⟩)
      (by exact ⟨hcj.1, by push_cast; omega⟩)
    exact hEq
  obtain ⟨hbc,hij⟩ := slotInt_inj sw b c hhi h0i hi h0j hj he
  exact Prod.ext hbc (Fin.ext (by exact_mod_cast hij))

theorem signedEvenDiff_positive (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    signedEvenDiff h sw b i ∈ positiveLengths (4*(2*h)+1) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hb := slotInt_bounds sw b hhi (by positivity) hi
  exact intLength_mem_pos (k:=2*h) ⟨hb.1, by push_cast; omega⟩

/-- The actual positive modular value is the signed integer slot length. -/
theorem signedEvenDiff_val (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (b : Bool) (i : Fin (2*h)) :
    ((signedEvenDiff h sw b i).val:ℤ)=slotInt (h:ℤ) sw b i.val := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  have hb := slotInt_bounds sw b hhi (by positivity) hi
  change (((slotInt (h:ℤ) sw b i.val : W h)).val:ℤ)=_
  rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega)]
  push_cast
  omega

theorem signedEvenDiff_surj (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (x : W h)
    (hx : x∈positiveLengths (4*(2*h)+1)) :
    ∃ b i, signedEvenDiff h sw b i=x := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hxv := (mem_positiveLengths_iff x).mp hx
  have hx0 : 1≤(x.val:ℤ) := by exact_mod_cast hxv.1
  have hx1 : (x.val:ℤ)≤4*(h:ℤ) := by
    have ht : x.val≤4*h := by omega
    exact_mod_cast ht
  obtain ⟨b,j,hj,hju,he⟩ := slotInt_surj sw hhi hx0 hx1
  let i : Fin (2*h) := ⟨j.toNat,by omega⟩
  refine ⟨b,i,ZMod.val_injective _ ?_⟩
  have hij : (i.val:ℤ)=j := by dsimp [i]; omega
  have hv := signedEvenDiff_val h sw hh b i
  rw [hij,he] at hv
  exact_mod_cast hv

theorem signedEvenLabel_injective (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (ha : admissible h sw) :
    Function.Injective (signedEvenLabel h sw) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  apply zLabel_injective
  · intro q hq hu
    push_cast at hu ⊢
    obtain ⟨h1,h2⟩ := label_range hhi ha hq (by omega)
    exact ⟨h1,by omega⟩
  · intro q r hq hqr hru he
    push_cast at hru
    exact (ne_of_lt hqr) (label_inj hhi ha hq (by omega) (by omega) (by omega) he)

theorem signedEven_key (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (ha : admissible h sw) (b : Bool) (i : Fin (2*h)) :
    s((pairForSide (signedEvenLabel h sw) b i).1,(pairForSide (signedEvenLabel h sw) b i).2) ∈
      edgeOrbit (signedEvenDiff h sw b i) := by
  have hhi : 1≤(h:ℤ) := by exact_mod_cast hh
  have hi : (i.val:ℤ)<2*(h:ℤ) := by exact_mod_cast i.isLt
  cases b
  · exact zLabel_left_orbit (label h sw) i _
      (left_cyclic_length hhi ha (by positivity) hi)
  · exact zLabel_right_orbit (label h sw) i _
      (right_cyclic_length hhi ha (by positivity) hi)


/-- A signed slot has exactly the default length in its selected parity class. -/
theorem signedEvenDiff_switch (h : ℕ) (sw : ℤ → Bool) (b : Bool) (i : Fin (2*h)) :
    signedEvenDiff h sw b i =
      defaultEvenDiff h (if sw (pairIndex h i.val) then !b else b) i := by
  cases b <;> cases hs : sw (pairIndex h i.val) <;>
    simp [signedEvenDiff,defaultEvenDiff,compositeIntSlotDiff,slotInt,hs]

#print axioms signedEvenDiff_injective
#print axioms signedEvenDiff_positive
#print axioms signedEvenDiff_val
#print axioms signedEvenDiff_surj
#print axioms signedEvenLabel_injective
#print axioms signedEven_key
#print axioms signedEvenDiff_switch

end CompositeSignedEvenKey
