/- SPDX-License-Identifier: MIT -/
import CompositeDependentMaskFamilies
namespace CompositeDependentChoiceCount
open Finset EvenEPG EPGHole EPGGraph OddEPG EPGGeneral
open CompositeDependentMaskFamilies CompositeSignedEvenKey CompositeBroadSignedFamily CompositeDefaultEvenKey CompositeArbitrarySlotPairing
noncomputable section
def freeFirst (h : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (h-1)).filter (fun j => h ≤ 3*j+2)

def freeSecond (h : ℤ) : Finset ℤ :=
  (Finset.Icc 2 h).filter (fun i => 2*h+2 < 3*i)

def dependentFirst (h : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (h-1)).filter (fun j => 3*j+2 < h ∧ 2*h+2 < 9*j+9)

def partnerSet (h : ℤ) : Finset ℤ :=
  (dependentFirst h).image (fun j => 3*j+3)

theorem mem_freeFirst {h j : ℤ} :
    j ∈ freeFirst h ↔ 0 ≤ j ∧ j < h ∧ h ≤ 3*j+2 := by
  simp only [freeFirst,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem mem_freeSecond {h i : ℤ} :
    i ∈ freeSecond h ↔ 2 ≤ i ∧ i ≤ h ∧ 2*h+2 < 3*i := by
  simp only [freeSecond,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem mem_dependentFirst {h j : ℤ} :
    j ∈ dependentFirst h ↔ 0 ≤ j ∧ j < h ∧ 3*j+2 < h ∧ 2*h+2 < 9*j+9 := by
  simp only [dependentFirst,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem partner_mem_second {h j : ℤ} (hj : j ∈ dependentFirst h) :
    3*j+3 ∈ freeSecond h := by
  rw [mem_dependentFirst] at hj
  rw [mem_freeSecond]
  omega

theorem partner_subset (h : ℤ) : partnerSet h ⊆ freeSecond h := by
  intro i hi
  rw [partnerSet,Finset.mem_image] at hi
  obtain ⟨j,hj,rfl⟩ := hi
  exact partner_mem_second hj

theorem partner_card (h : ℤ) : (partnerSet h).card = (dependentFirst h).card := by
  unfold partnerSet
  exact Finset.card_image_of_injective _ (by intro x y he; change 3*x+3=3*y+3 at he; omega)

abbrev Choice (h : ℤ) :=
  ((↑(freeFirst h) : Type) → Bool) ×
    (((↑(freeSecond h \ partnerSet h) : Type) → Bool) ×
      ((↑(dependentFirst h) : Type) → Fin 3))

/-- Three states encode (first off, partner off), (first off, partner on),
and (first on, partner on). Independent coordinates stay Boolean. -/
def choiceSwap (h : ℤ) (p : Choice h) (i : ℤ) : Bool :=
  if h < i then
    if hf : i-h-1 ∈ freeFirst h then p.1 ⟨_,hf⟩
    else if hd : i-h-1 ∈ dependentFirst h then decide (p.2.2 ⟨_,hd⟩ = 2)
    else false
  else
    if hb : i ∈ freeSecond h \ partnerSet h then p.2.1 ⟨_,hb⟩
    else if hp : i/3-1 ∈ dependentFirst h ∧ i=3*(i/3-1)+3 then
      decide (p.2.2 ⟨_,hp.1⟩ ≠ 0)
    else false

theorem choiceSwap_free_first {h : ℤ} (p : Choice h) (j : ↑(freeFirst h)) :
    choiceSwap h p (h+j.val+1) = p.1 j := by
  have hj := mem_freeFirst.mp j.property
  unfold choiceSwap
  rw [if_pos (show h < h+j.val+1 by omega)]
  have he : h+j.val+1-h-1=j.val := by omega
  simp only [he]
  rw [dif_pos j.property]

theorem choiceSwap_free_second {h : ℤ} (p : Choice h)
    (i : ↑(freeSecond h \ partnerSet h)) :
    choiceSwap h p i.val = p.2.1 i := by
  have hi := mem_freeSecond.mp (Finset.mem_sdiff.mp i.property).1
  unfold choiceSwap
  rw [if_neg (show ¬ h < i.val by omega),dif_pos i.property]

theorem choiceSwap_dependent_first {h : ℤ} (p : Choice h) (j : ↑(dependentFirst h)) :
    choiceSwap h p (h+j.val+1) = decide (p.2.2 j=2) := by
  have hj := mem_dependentFirst.mp j.property
  unfold choiceSwap
  rw [if_pos (show h < h+j.val+1 by omega)]
  have he : h+j.val+1-h-1=j.val := by omega
  simp only [he]
  rw [dif_neg (show j.val ∉ freeFirst h by rw [mem_freeFirst]; omega),
    dif_pos j.property]

theorem choiceSwap_partner {h : ℤ} (p : Choice h) (j : ↑(dependentFirst h)) :
    choiceSwap h p (3*j.val+3) = decide (p.2.2 j≠0) := by
  have hj := mem_dependentFirst.mp j.property
  have hp : 3*j.val+3 ∈ partnerSet h :=
    Finset.mem_image.mpr ⟨_,j.property,rfl⟩
  unfold choiceSwap
  rw [if_neg (show ¬ h < 3*j.val+3 by omega)]
  rw [dif_neg (show 3*j.val+3 ∉ freeSecond h \ partnerSet h from
    fun h => (Finset.mem_sdiff.mp h).2 hp)]
  have he : (3*j.val+3)/3-1=j.val := by omega
  simp only [he]
  rw [dif_pos ⟨j.property,trivial⟩]

/-- Every coordinate choice produces an admissible dependent swap function. -/
theorem choiceSwap_admissible (h : ℤ) (p : Choice h) :
    admissibleDependent h (choiceSwap h p) := by
  intro i hs
  by_cases hi : h < i
  · unfold choiceSwap at hs
    rw [if_pos hi] at hs
    by_cases hf : i-h-1 ∈ freeFirst h
    · have ht := mem_freeFirst.mp hf
      exact Or.inl ⟨hi,by omega,Or.inl (by omega)⟩
    · rw [dif_neg hf] at hs
      by_cases hd : i-h-1 ∈ dependentFirst h
      · rw [dif_pos hd,decide_eq_true_eq] at hs
        have ht := mem_dependentFirst.mp hd
        left
        refine ⟨hi,by omega,Or.inr ?_⟩
        let j : ↑(dependentFirst h) := ⟨i-h-1,hd⟩
        have he : 3*i-3*h=3*j.val+3 := by dsimp [j]; omega
        rw [he,choiceSwap_partner,decide_eq_true_eq]
        change p.2.2 j=2 at hs
        rw [hs]
        decide
      · rw [dif_neg hd] at hs
        contradiction
  · unfold choiceSwap at hs
    rw [if_neg hi] at hs
    by_cases hb : i ∈ freeSecond h \ partnerSet h
    · exact Or.inr (mem_freeSecond.mp (Finset.mem_sdiff.mp hb).1)
    · rw [dif_neg hb] at hs
      by_cases hp : i/3-1 ∈ dependentFirst h ∧ i=3*(i/3-1)+3
      · have ht := mem_dependentFirst.mp hp.1
        exact Or.inr ⟨by omega,by omega,by omega⟩
      · rw [dif_neg hp] at hs
        contradiction

/-- The encoded states can be recovered from the swap bits. -/
theorem choiceSwap_inj (h : ℤ) : Function.Injective (choiceSwap h) := by
  intro p q he
  apply Prod.ext
  · funext j
    rw [← choiceSwap_free_first p j,← choiceSwap_free_first q j,he]
  · apply Prod.ext
    · funext i
      rw [← choiceSwap_free_second p i,← choiceSwap_free_second q i,he]
    · funext j
      have hf := congrFun he (h+j.val+1)
      rw [choiceSwap_dependent_first,choiceSwap_dependent_first] at hf
      have hp := congrFun he (3*j.val+3)
      rw [choiceSwap_partner,choiceSwap_partner] at hp
      revert hf hp
      generalize p.2.2 j=a
      generalize q.2.2 j=b
      fin_cases a <;> fin_cases b <;> simp

theorem choice_card (h : ℤ) :
    Fintype.card (Choice h) =
      2^(freeFirst h).card *
        (2^((freeSecond h).card-(dependentFirst h).card)*3^(dependentFirst h).card) := by
  simp only [Choice,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Fintype.card_fin]
  rw [Finset.card_sdiff_of_subset (partner_subset h),partner_card]

theorem freeFirst_interval {h : ℤ} (hh : 1 ≤ h) :
    freeFirst h = Finset.Icc (h/3) (h-1) := by
  ext j
  rw [mem_freeFirst,Finset.mem_Icc]
  omega

theorem freeSecond_interval {h : ℤ} (hh : 1 ≤ h) :
    freeSecond h = Finset.Icc ((2*h+2)/3+1) h := by
  ext i
  rw [mem_freeSecond,Finset.mem_Icc]
  omega

theorem dependentFirst_interval {h : ℤ} (hh : 1 ≤ h) :
    dependentFirst h = Finset.Icc ((2*h+2)/9) (h/3-1) := by
  ext j
  rw [mem_dependentFirst,Finset.mem_Icc]
  omega

theorem freeFirst_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (freeFirst (h:ℤ)).card = h-h/3 := by
  rw [freeFirst_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

theorem freeSecond_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (freeSecond (h:ℤ)).card = h-(2*h+2)/3 := by
  rw [freeSecond_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

theorem dependentFirst_card_nat {h : ℕ} (hh : 1 ≤ h) :
    (dependentFirst (h:ℤ)).card = h/3-(2*h+2)/9 := by
  rw [dependentFirst_interval (by exact_mod_cast hh),Int.card_Icc]
  omega

section
variable (h : ℕ)
/-- Membership of an odd length detects its own swap bit. -/
theorem odd_length_mem_slots_iff (sw : ℤ → Bool) (hh : 1 ≤ h)
    {i : ℤ} (hi : 1 ≤ i) (hu : i ≤ 2*(h:ℤ)) :
    ((2*i-1:ℤ):ZMod (4*(2*h)+1)) ∈ slotLengthSet (signedEvenDiff h sw false) ↔ sw i=false := by
  classical
  have hh' : 1≤(h:ℤ) := by exact_mod_cast hh
  rw [← int_left_odd_iff sw hh' hi hu]
  unfold slotLengthSet
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,he⟩
    have hj : (j.val:ℤ)<2*(h:ℤ) := by exact_mod_cast j.isLt
    have hj0 : 0≤(j.val:ℤ) := by positivity
    refine ⟨j.val,hj0,hj,?_⟩
    apply intLength_cast_inj (k:=2*h) _ _ he
    · have := slotInt_bounds sw false hh' hj0 hj
      push_cast
      exact ⟨this.1,by omega⟩
    · push_cast
      exact ⟨by omega,by omega⟩
  · rintro ⟨j,hj,hju,he⟩
    let q : Fin (2*h) := ⟨j.toNat,by omega⟩
    refine ⟨q,?_⟩
    change ((slotInt (h:ℤ) sw false (q.val:ℤ)):ZMod (4*(2*h)+1)) = _
    have hq : (q.val:ℤ)=j := by dsimp [q]; omega
    rw [hq,he]

/-- Distinct admissible swap functions produce distinct actual connection sets. -/
theorem slotLengths_inj_dep (hh : 1 ≤ h) {sw tw : ℤ → Bool}
    (ha : admissibleDependent h sw) (hb : admissibleDependent h tw)
    (he : slotLengthSet (signedEvenDiff h sw false) = slotLengthSet (signedEvenDiff h tw false)) : sw=tw := by
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ 2*(h:ℤ)
  · have hs := odd_length_mem_slots_iff h sw hh hi.1 hi.2
    have ht := odd_length_mem_slots_iff h tw hh hi.1 hi.2
    rw [he] at hs
    cases h1 : sw i <;> cases h2 : tw i <;> simp_all
  · cases hs : sw i <;> cases ht : tw i <;> try rfl
    · have htmp := hb i ht
      rcases htmp with h1|h1 <;> omega
    · have htmp := ha i hs
      rcases htmp with h1|h1 <;> omega

end

def dependentChoiceFamily (h : ℕ) : Finset (Finset (ZMod (4*(2*h)+1))) :=
  Finset.univ.image (fun p : Choice (h:ℤ) => slotLengthSet (signedEvenDiff h (choiceSwap h p) false))

theorem dependentChoiceFamily_card (h : ℕ) (hh : 1 ≤ h) :
    (dependentChoiceFamily h).card =
      2^(freeFirst h).card *
        (2^((freeSecond h).card-(dependentFirst h).card)*3^(dependentFirst h).card) := by
  unfold dependentChoiceFamily
  rw [Finset.card_image_of_injective,Finset.card_univ,choice_card]
  intro p q he
  exact choiceSwap_inj _ (slotLengths_inj_dep h hh
    (choiceSwap_admissible _ _) (choiceSwap_admissible _ _) he)

theorem dependentChoiceFamily_simple_card (h : ℕ) (hh : 1 ≤ h) :
    let d := h/3-(2*h+2)/9
    (dependentChoiceFamily h).card = 2^(h-d)*3^d := by
  dsimp
  rw [dependentChoiceFamily_card h hh,freeFirst_card_nat hh,freeSecond_card_nat hh,dependentFirst_card_nat hh]
  have he : (h-h/3)+(h-(2*h+2)/3-(h/3-(2*h+2)/9))=h-(h/3-(2*h+2)/9) := by omega
  rw [← mul_assoc,← pow_add,he]

theorem dependentChoiceFamily_class1 (h : ℕ) (hh : 1 ≤ h)
    (hc : ∀ p : Choice (h:ℤ), SlotsCompatible (2*h) (signedEvenDiff h (choiceSwap h p))) :
    ∀ S∈dependentChoiceFamily h, HasChromaticIndex (extendedPetersen S) (2*(2*h)+1) := by
  intro S hS
  obtain ⟨p,_,rfl⟩ := mem_image.mp hS
  exact dependent_even_actual h _ hh (choiceSwap_admissible _ _) (hc p)

#print axioms partner_subset
#print axioms partner_card
#print axioms choiceSwap_admissible
#print axioms choiceSwap_inj
#print axioms choice_card
#print axioms freeFirst_card_nat
#print axioms freeSecond_card_nat
#print axioms dependentFirst_card_nat
#print axioms odd_length_mem_slots_iff
#print axioms slotLengths_inj_dep
#print axioms dependentChoiceFamily_card
#print axioms dependentChoiceFamily_simple_card
#print axioms dependentChoiceFamily_class1
end
end CompositeDependentChoiceCount
