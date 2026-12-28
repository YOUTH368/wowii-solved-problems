/- SPDX-License-Identifier: MIT -/
import FiniteKeyCoverage33
import SemiprimeKeyedGraph

namespace FiniteKeyBridge33
open Finset EPGGraph EPGOrbit EPGHole EPGGeneral OddEPG EvenEPG
open CompositeKeyedLayer CompositeAbstractKeyedEPG SemiprimeKeyedGraph
open FiniteKeyBase33 FiniteKeyCoverage33
abbrev V := ZMod 33

def f (P : List ℕ) (i : Fin 16) : V := fN P i
def d (P : List ℕ) (b : Bool) (i : Fin 8) : V := dN P b i

theorem fN_bound (P : List ℕ) (h : GoodIndexed P) (i : Fin 16) : fN P i<33 := by
  have hm : fN P i ∈ List.ofFn (fN P) := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h.2.1 _ hm)

theorem dN_bounds (P : List ℕ) (h : GoodIndexed P) (b : Bool) (i : Fin 8) : 0<dN P b i ∧ dN P b i≤16 := by
  have hm : dN P b i∈allD P := by
    cases b
    · exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hh := List.all_eq_true.mp h.2.2.2 _ hm
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2⟩

theorem dN_injective (P : List ℕ) (h : GoodIndexed P) : Function.Injective (fun p : Bool×Fin 8=>dN P p.1 p.2) := by
  obtain ⟨hL,hR,hD⟩:=List.nodup_append'.mp h.2.2.1
  intro ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c
  · exact Prod.ext rfl (List.nodup_ofFn.mp hL he)
  · exact False.elim (List.disjoint_left.mp hD (List.mem_ofFn.mpr ⟨i,rfl⟩) (List.mem_ofFn.mpr ⟨j,he.symm⟩))
  · exact False.elim (List.disjoint_left.mp hD (List.mem_ofFn.mpr ⟨j,rfl⟩) (List.mem_ofFn.mpr ⟨i,he⟩))
  · exact Prod.ext rfl (List.nodup_ofFn.mp hR he)

theorem f_inj (P : List ℕ) (h : GoodIndexed P) : Function.Injective (f P) := by
  intro i j he
  apply List.nodup_ofFn.mp h.1
  have hh := congrArg ZMod.val he
  simpa only [f,ZMod.val_natCast_of_lt (fN_bound P h i),ZMod.val_natCast_of_lt (fN_bound P h j)] using hh

theorem d_inj (P : List ℕ) (h : GoodIndexed P) : Function.Injective (fun p : Bool×Fin 8=>d P p.1 p.2) := by
  intro ⟨b,i⟩ ⟨c,j⟩ he
  apply dN_injective P h
  have hh := congrArg ZMod.val he
  simpa only [d,ZMod.val_natCast_of_lt (show dN P b i<33 by have:=dN_bounds P h b i;omega),
    ZMod.val_natCast_of_lt (show dN P c j<33 by have:=dN_bounds P h c j;omega)] using hh

theorem d_mem (P : List ℕ) (h : GoodIndexed P) (b : Bool) (i : Fin 8) : d P b i∈positiveLengths 33 := by
  have hb:=dN_bounds P h b i
  rw [mem_positiveLengths_iff,d,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem d_onto (P : List ℕ) (h : GoodIndexed P) (x : V) (hx : x∈positiveLengths 33) : ∃ b i,d P b i=x := by
  let D : Finset V := (univ : Finset (Bool×Fin 8)).image (fun p=>d P p.1 p.2)
  have hsub : D⊆positiveLengths 33 := by
    intro y hy
    obtain ⟨⟨b,i⟩,_,rfl⟩:=mem_image.mp hy
    exact d_mem P h b i
  have hc : D.card=16 := by
    dsimp [D]
    rw [card_image_of_injective _ (d_inj P h),card_univ]
    decide
  have hp : (positiveLengths 33).card=16 := by decide
  have hEq := eq_of_subset_of_card_le hsub (by omega : (positiveLengths 33).card≤D.card)
  have hm : x∈D := hEq.symm ▸ hx
  obtain ⟨⟨b,i⟩,_,he⟩:=mem_image.mp hm
  exact ⟨b,i,he⟩

theorem epos_even (i : Fin 8) : epos false i=evenPos i := rfl
theorem epos_odd (i : Fin 8) : epos true i=oddPos i := rfl

theorem epos_even_succ (i : Fin 8) : epos false i+1=oddPos i := by
  apply Fin.ext
  simp [epos,Fin.val_add,oddPos]
  omega

theorem epos_odd_succ (i : Fin 8) : epos true i+1=nextEvenPos i := by
  apply Fin.ext
  simp [epos,Fin.val_add,nextEvenPos]
  split <;> omega

theorem folded_orbit (a b : ℕ) (ha : a<33) (hb : b<33) :
  s((a:V),(b:V))∈edgeOrbit ((folded a b:ℕ):V) := by
  let r := (b+33-a)%33
  have hr : r<33 := Nat.mod_lt _ (by decide)
  have he : (r:V)=(b:V)-(a:V) := by
    dsimp [r]
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add]
    rw [show ((33:ℕ):V)=0 from ZMod.natCast_self 33,add_zero]
  apply (edgeOrbit_mem_iff _ _ _).mpr
  change (b:V)-(a:V)=((min r (33-r):ℕ):V) ∨ (a:V)-(b:V)=((min r (33-r):ℕ):V)
  by_cases hh : r≤33-r
  · rw [min_eq_left hh]; exact Or.inl he.symm
  · rw [min_eq_right (by omega),Nat.cast_sub (by omega)]
    right
    rw [show ((33:ℕ):V)=0 from ZMod.natCast_self 33,he]
    abel

theorem d_key (P : List ℕ) (h : GoodIndexed P) (b : Bool) (i : Fin 8) :
  s((pairForSide (f P) b i).1,(pairForSide (f P) b i).2)∈edgeOrbit (d P b i) := by
  have hh := folded_orbit (fN P (epos b i)) (fN P (epos b i+1)) (fN_bound P h _) (fN_bound P h _)
  cases b
  · have he := epos_even_succ i
    rw [epos_even] at he
    simpa only [pairForSide,Bool.false_eq_true,if_false,f,d,dN,epos_even,he] using hh
  · have he := epos_odd_succ i
    rw [epos_odd] at he
    simpa only [pairForSide,if_true,f,d,dN,epos_odd,he] using hh

theorem all_factors_33 (R : Finset V) (hR : R⊆positiveLengths 33) (hc : R.card=8) : HasFactors (extendedPetersen R) 17 := by
  let S := R.image ZMod.val
  have hs : S⊆Icc 1 16 := by
    intro a ha
    obtain ⟨r,hr,rfl⟩:=mem_image.mp ha
    have hh:=(mem_positiveLengths_iff r).mp (hR hr)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hsc : S.card=8 := by
    dsimp [S]
    rw [card_image_of_injective _ (ZMod.val_injective 33),hc]
  obtain ⟨P,hP,hEq⟩:=all_sets_indexed S hs hsc
  have hL : slotLengthSet (d P false)=R := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩:=mem_image.mp hx
      have hm : dN P false i∈S := by rw [←hEq];exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨r,hr,he⟩:=mem_image.mp hm
      have he' : r=x := by
        apply ZMod.val_injective 33
        rw [he,←hi,d,ZMod.val_natCast_of_lt (by have :=dN_bounds P hP false i;omega)]
      exact he' ▸ hr
    · intro hx
      have hm : x.val∈S := mem_image.mpr ⟨x,hx,rfl⟩
      rw [←hEq] at hm
      obtain ⟨i,_,he⟩:=mem_image.mp hm
      exact mem_image.mpr ⟨i,mem_univ _,by rw [d,he,ZMod.natCast_zmod_val]⟩
  rw [←hL]
  exact semiprime_rainbow_factors 8 11 (by decide) (by decide) (by decide) (d P) (d_inj P hP)
    (d_mem P hP) (d_onto P hP) (f P) (f_inj P hP) (d_key P hP)

theorem all_class1_33 (R : Finset V) (hR : R⊆positiveLengths 33) (hc : R.card=8) : HasChromaticIndex (extendedPetersen R) 17 := by
  classical
  exact hasFactors_chromaticIndex _ (all_factors_33 R hR hc)

#print axioms all_factors_33
#print axioms all_class1_33
end FiniteKeyBridge33
