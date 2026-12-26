/- SPDX-License-Identifier: MIT -/
import EvenEPGDependentDistinct
set_option warningAsError true
namespace EvenEPG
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

variable (h : ℕ) [Fact (4*(2*h)+1).Prime]

noncomputable def finiteDependentFamily : Finset (Finset (ZMod (4*(2*h)+1))) :=
  Finset.univ.image (fun p : Choice (h:ℤ) => prescribedEvenLengths h (choiceSwap h p))

/-- Exact finite cardinal of a family of literal Class-1 connection sets. -/
theorem finiteDependentFamily_card (hh : 1 ≤ h) :
    (finiteDependentFamily h).card =
      2^(freeFirst h).card *
        (2^((freeSecond h).card-(dependentFirst h).card)*3^(dependentFirst h).card) := by
  unfold finiteDependentFamily
  rw [Finset.card_image_of_injective,Finset.card_univ,choice_card]
  intro p q he
  exact choiceSwap_inj _ (prescribedEvenLengths_inj_dep h hh
    (choiceSwap_admissible _ _) (choiceSwap_admissible _ _) he)

/-- Each counted set carries the actual exact chromatic-index result. -/
theorem finiteDependentFamily_class1 (hh : 1 ≤ h) {S : Finset (ZMod (4*(2*h)+1))}
    (hS : S ∈ finiteDependentFamily h) :
    EPGHole.HasChromaticIndex (EPGGraph.extendedPetersen S) (2*(2*h)+1) := by
  rw [finiteDependentFamily,Finset.mem_image] at hS
  obtain ⟨p,_,rfl⟩ := hS
  exact even_prime_dependent_chromaticIndex h _ hh (choiceSwap_admissible _ _)

#print axioms partner_subset
#print axioms partner_card
#print axioms choiceSwap_admissible
#print axioms choiceSwap_inj
#print axioms choice_card
#print axioms finiteDependentFamily_card
#print axioms finiteDependentFamily_class1
end
end EvenEPG
