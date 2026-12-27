/- SPDX-License-Identifier: MIT -/
import CompositeSignedEvenKey

namespace CompositeSafeSquareSwaps
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral EvenEPG Finset
open CompositeDefaultEvenKey CompositeSignedEvenKey CompositePrimeSquareEPG SquareEPG SquareKeyedLayer

/-- A permitted switch touches only units whose positive lengths exceed p.
Then no nonunit or any of its quotient partners can be moved. -/
def SafeSquareSwaps (h p : ℕ) (sw : ℤ → Bool) : Prop :=
  ∀ i : Fin (2*h), sw (pairIndex h i.val)=true →
    ∀ b : Bool, ¬ p∣(defaultEvenDiff h b i).val ∧ p<(defaultEvenDiff h b i).val

theorem signed_square_closed (h p : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (hs : SafeSquareSwaps h p sw) :
    ∀ b i, ¬ (4*(2*h)+1).Coprime (signedEvenDiff h sw b i).val →
      ∃ j, (signedEvenDiff h sw b j).val=(signedEvenDiff h sw b i).val/p := by
  intro b i hnu
  have ha : (signedEvenDiff h sw b i).val ∈ Finset.Icc 1 (2*(2*h)) := by
    have hv := (mem_positiveLengths_iff _).mp (signedEvenDiff_positive h sw hh b i)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨hf,hq0,hqlt,hunit⟩ := square_nonunit_factor (2*h) p
    (signedEvenDiff h sw b i).val hn hp ha hnu
  have hdiv : p∣(signedEvenDiff h sw b i).val := ⟨_,hf⟩
  have hsi : sw (pairIndex h i.val)=false := by
    cases he : sw (pairIndex h i.val)
    · rfl
    · have heq := signedEvenDiff_switch h sw b i
      simp [he] at heq
      rw [heq] at hdiv
      exact False.elim ((hs i he (!b)).1 hdiv)
  have hei := signedEvenDiff_switch h sw b i
  simp [hsi] at hei
  have hnu' : ¬ (4*(2*h)+1).Coprime (defaultEvenDiff h b i).val := by rwa [hei] at hnu
  obtain ⟨j,hj⟩ := prime_square_default_closed h p hh hn hp hp3 b i hnu'
  have hsj : sw (pairIndex h j.val)=false := by
    cases he : sw (pairIndex h j.val)
    · rfl
    · have hlarge := (hs j he b).2
      rw [hj,←hei] at hlarge
      omega
  have hej := signedEvenDiff_switch h sw b j
  simp [hsj] at hej
  exact ⟨j,by rw [hej,hei]; exact hj⟩

theorem safe_square_signed_chromaticIndex (h p : ℕ) (sw : ℤ → Bool) (hh : 1≤h)
    (hn : 4*(2*h)+1=p*p) (hp : p.Prime) (hp3 : 3≤p)
    (ha : admissible h sw) (hs : SafeSquareSwaps h p sw) :
    HasChromaticIndex (extendedPetersen (slotLengthSet (signedEvenDiff h sw false))) (2*(2*h)+1) := by
  classical
  exact square_rainbow_chromaticIndex (2*h) p (by omega) hn hp hp3
    (signedEvenDiff h sw) (signed_square_closed h p sw hh hn hp hp3 hs)
    (signedEvenDiff_injective h sw hh) (signedEvenDiff_positive h sw hh)
    (signedEvenDiff_surj h sw hh) (signedEvenLabel h sw)
    (signedEvenLabel_injective h sw hh ha) (signedEven_key h sw hh ha)

/-- Exact recoverability of the individual swap bit from the layer set:
the default odd length of a rank belongs to the signed false layer iff
that rank was not swapped. -/
theorem unswapped_length_mem (h : ℕ) (sw : ℤ → Bool) (hh : 1≤h) (i : Fin (2*h)) :
    defaultEvenDiff h false i ∈ slotLengthSet (signedEvenDiff h sw false) ↔
      sw (pairIndex h i.val)=false := by
  classical
  constructor
  · intro hi
    obtain ⟨j,_,he⟩ := mem_image.mp hi
    rw [signedEvenDiff_switch] at he
    have hprod := defaultEvenDiff_injective h hh
      (a₁:=(if sw (pairIndex h j.val) then !false else false,j))
      (a₂:=(false,i)) he
    have hji := congrArg Prod.snd hprod
    have hb := congrArg Prod.fst hprod
    change j=i at hji
    subst j
    cases hs : sw (pairIndex h i.val) <;> simp_all
  · intro hs
    apply mem_image.mpr
    refine ⟨i,mem_univ _,?_⟩
    simp [signedEvenDiff_switch,hs]

/-- Distinct bits in the admissible pair-index range give distinct layer
sets. No comparison of graph isomorphism classes is asserted. -/
theorem signed_layer_recovers_bit (h : ℕ) (sw tw : ℤ → Bool) (hh : 1≤h)
    (he : slotLengthSet (signedEvenDiff h sw false)=slotLengthSet (signedEvenDiff h tw false))
    (a : ℤ) (ha : 1≤a) (hau : a≤2*(h:ℤ)) : sw a=tw a := by
  obtain ⟨j,hj,hju,hidx⟩ := pairIndex_surj (h:=h) (i:=a) (by exact_mod_cast hh) ha hau
  let i : Fin (2*h) := ⟨j.toNat,by omega⟩
  have hij : (i.val:ℤ)=j := by dsimp [i]; omega
  have hsw := unswapped_length_mem h sw hh i
  have htw := unswapped_length_mem h tw hh i
  rw [he,hij,hidx] at hsw
  rw [hij,hidx] at htw
  cases h1 : sw a <;> cases h2 : tw a <;> simp_all

#print axioms signed_square_closed
#print axioms safe_square_signed_chromaticIndex
#print axioms unswapped_length_mem
#print axioms signed_layer_recovers_bit
end CompositeSafeSquareSwaps
