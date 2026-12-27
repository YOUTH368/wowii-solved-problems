/- SPDX-License-Identifier: MIT -/
import CompositeOddPowerSafeSwaps

namespace CompositeOddPowerSwapCount
open Set EPGHole EPGOrbit EPGGraph OddEPG EPGGeneral Finset
open CompositeOddPowerSafeSwaps CompositeSafeSwapCount
noncomputable section

theorem odd_unswapped_length_mem (k : ℕ) (order : ℤ → ℤ) (sw : ℤ → Bool)
    (ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ))) (i : Fin k) :
    slotDiff k order (fun _=>false) false i ∈ slotLengthSet (slotDiff k order sw false) ↔
      sw (order (slot i))=false := by
  classical
  constructor
  · intro hi
    obtain ⟨j,_,he⟩ := mem_image.mp hi
    rw [odd_slot_switch] at he
    have hprod := slotDiff_inj (fun _=>false) ord
      (a₁:=(if sw (order (slot j)) then !false else false,j))
      (a₂:=(false,i)) he
    have hji := congrArg Prod.snd hprod
    have hb := congrArg Prod.fst hprod
    change j=i at hji
    subst j
    cases hs : sw (order (slot i)) <;> simp_all
  · intro hs
    apply mem_image.mpr
    refine ⟨i,mem_univ _,?_⟩
    simp [odd_slot_switch,hs]

theorem odd_prescribed_recovers_bit (k : ℕ) (sw tw : ℤ → Bool)
    (he : prescribedLengths k sw=prescribedLengths k tw)
    (a : ℤ) (ha : 1≤a) (hau : a≤(k:ℤ)) : sw a=tw a := by
  let order : ℤ → ℤ := fun x=>x
  have ord : BijOn order (Set.Icc 1 (k:ℤ)) (Set.Icc 1 (k:ℤ)) :=
    ⟨fun _ hx => hx,fun _ _ _ _ h => h,fun x hx => ⟨x,hx,rfl⟩⟩
  obtain ⟨i,hi⟩ := slot_surj (k:=k) (j:=a) ⟨ha,hau⟩
  have hi' : order (slot i)=a := hi
  have he' : slotLengthSet (slotDiff k order sw false)=
      slotLengthSet (slotDiff k order tw false) := by
    change sideDiffs k order sw false=sideDiffs k order tw false
    rw [sideDiffs_eq_prescribed sw ord,sideDiffs_eq_prescribed tw ord,he]
  have hsw := odd_unswapped_length_mem k order sw ord i
  have htw := odd_unswapped_length_mem k order tw ord i
  rw [he',hi'] at hsw
  rw [hi'] at htw
  cases h1 : sw a <;> cases h2 : tw a <;> simp_all

def oddSafeLayer (k : ℕ) (T : Finset ℕ) : Finset (ZMod (4*k+1)) :=
  prescribedLengths k (subsetSwitch T)

def oddSafeFamily (k : ℕ) (U : Finset ℕ) : Finset (Finset (ZMod (4*k+1))) :=
  U.powerset.image (oddSafeLayer k)

theorem oddSafeLayer_injOn_powerset (k : ℕ) (U : Finset ℕ)
    (hU : ∀ a∈U,1≤a∧a≤k) :
    Set.InjOn (oddSafeLayer k) (U.powerset : Set (Finset ℕ)) := by
  intro S hS T hT he
  have hSu := mem_powerset.mp hS
  have hTu := mem_powerset.mp hT
  ext a
  by_cases hau : a∈U
  · obtain ⟨ha0,ha1⟩ := hU a hau
    have hb := odd_prescribed_recovers_bit k (subsetSwitch S) (subsetSwitch T) he
      (a:ℤ) (by exact_mod_cast ha0) (by exact_mod_cast ha1)
    simp [subsetSwitch] at hb
    exact hb
  · have hns : a∉S := fun h => hau (hSu h)
    have hnt : a∉T := fun h => hau (hTu h)
    simp [hns,hnt]

theorem oddSafeFamily_card (k : ℕ) (U : Finset ℕ) (hU : ∀ a∈U,1≤a∧a≤k) :
    (oddSafeFamily k U).card=2^U.card := by
  rw [oddSafeFamily,card_image_of_injOn (oddSafeLayer_injOn_powerset k U hU),card_powerset]

theorem oddSafeFamily_chromaticIndex (k p e : ℕ) (hk : 3≤k) (hodd : k%2=1)
    (hn : 4*k+1=p^e) (hp : p.Prime) (hp3 : 3≤p)
    (U : Finset ℕ) (hU : ∀ a∈U, OddSafeIndex k p (p^(e-1)) (a:ℤ)) :
    ∀ R∈oddSafeFamily k U, HasChromaticIndex (extendedPetersen R) (2*k+1) := by
  intro R hR
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hR
  have htU : T⊆U := mem_powerset.mp hT
  have hs (a : ℤ) (hsa : subsetSwitch T a=true) : OddSafeIndex k p (p^(e-1)) a := by
    have ht : 0≤a ∧ a.toNat∈T := of_decide_eq_true hsa
    have he : (a.toNat:ℤ)=a := by omega
    rw [←he]
    exact hU _ (htU ht.2)
  exact odd_power_safe_prescribed_chromaticIndex k p e hk hodd hn hp hp3 (subsetSwitch T) hs

#print axioms odd_unswapped_length_mem
#print axioms odd_prescribed_recovers_bit
#print axioms oddSafeLayer_injOn_powerset
#print axioms oddSafeFamily_card
#print axioms oddSafeFamily_chromaticIndex
end
end CompositeOddPowerSwapCount
